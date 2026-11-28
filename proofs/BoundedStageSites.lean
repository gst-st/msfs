import Std

/-!
A comparison of two ordinary sites fully faithfully represented in one category.
The common target may be obtained by composing one embedding with a supplied
ambient equivalence. Object lifts are data, so arrow lifting uses no choice.
The construction addresses the ordinary site component of (Idem-4).
-/
namespace MSFS.BoundedStageSites

universe u v w x y z

/-- Finish equalities by reflexivity after rewriting the category equations.
This avoids passing through propositional extensionality via `eq_self`. -/
local macro "category_simp" : tactic => `(tactic| (simp [-eq_self, -iff_self] <;> rfl))

structure Category where
  Obj : Type u
  Hom : Obj → Obj → Type v
  id : (a : Obj) → Hom a a
  comp : {a b c : Obj} → Hom a b → Hom b c → Hom a c
  id_comp : ∀ {a b} (f : Hom a b), comp (id a) f = f
  comp_id : ∀ {a b} (f : Hom a b), comp f (id b) = f
  assoc : ∀ {a b c d} (f : Hom a b) (g : Hom b c) (h : Hom c d),
    comp (comp f g) h = comp f (comp g h)

attribute [simp] Category.id_comp Category.comp_id Category.assoc

structure Iso (C : Category) (a b : C.Obj) where
  hom : C.Hom a b
  inv : C.Hom b a
  hom_inv : C.comp hom inv = C.id a
  inv_hom : C.comp inv hom = C.id b

attribute [simp] Iso.hom_inv Iso.inv_hom

variable {A : Category.{u,v}} {B : Category.{w,x}} {C : Category.{y,z}}

@[simp] theorem Iso.hom_inv_comp (e : Iso A a b) (f : A.Hom a c) :
    A.comp e.hom (A.comp e.inv f) = f := by rw [← A.assoc, e.hom_inv, A.id_comp]

@[simp] theorem Iso.inv_hom_comp (e : Iso A a b) (f : A.Hom b c) :
    A.comp e.inv (A.comp e.hom f) = f := by rw [← A.assoc, e.inv_hom, A.id_comp]

def Iso.symm (e : Iso A a b) : Iso A b a := ⟨e.inv, e.hom, e.inv_hom, e.hom_inv⟩

def Iso.trans (e : Iso A a b) (d : Iso A b c) : Iso A a c :=
  ⟨A.comp e.hom d.hom, A.comp d.inv e.inv, by category_simp, by category_simp⟩

structure Functor (A B : Category) where
  obj : A.Obj → B.Obj
  map : {a b : A.Obj} → A.Hom a b → B.Hom (obj a) (obj b)
  map_id : ∀ a, map (A.id a) = B.id (obj a)
  map_comp : ∀ {a b c} (f : A.Hom a b) (g : A.Hom b c),
    map (A.comp f g) = B.comp (map f) (map g)

attribute [simp] Functor.map_id Functor.map_comp

abbrev Functor.id (A : Category) : Functor A A := ⟨fun a => a, fun f => f, fun _ => rfl, fun _ _ => rfl⟩

abbrev Functor.then (F : Functor A B) (G : Functor B C) : Functor A C where
  obj a := G.obj (F.obj a)
  map f := G.map (F.map f)
  map_id _ := by category_simp
  map_comp _ _ := by category_simp

def Functor.mapIso (F : Functor A B) (e : Iso A a b) : Iso B (F.obj a) (F.obj b) :=
  ⟨F.map e.hom, F.map e.inv, by rw [← F.map_comp, e.hom_inv, F.map_id],
    by rw [← F.map_comp, e.inv_hom, F.map_id]⟩

structure FullyFaithful (F : Functor A B) where
  preimage : {a b : A.Obj} → B.Hom (F.obj a) (F.obj b) → A.Hom a b
  map_preimage : ∀ {a b} (f : B.Hom (F.obj a) (F.obj b)), F.map (preimage f) = f
  preimage_map : ∀ {a b} (f : A.Hom a b), preimage (F.map f) = f

attribute [simp] FullyFaithful.map_preimage FullyFaithful.preimage_map

theorem FullyFaithful.injective {F : Functor A B} (h : FullyFaithful F)
    {a b} {f g : A.Hom a b} (eq : F.map f = F.map g) : f = g := by
  simpa only [h.preimage_map] using congrArg (@h.preimage a b) eq

def FullyFaithful.liftIso {F : Functor A B} (h : FullyFaithful F) {a b}
    (e : Iso B (F.obj a) (F.obj b)) : Iso A a b :=
  ⟨h.preimage e.hom, h.preimage e.inv, h.injective (by category_simp), h.injective (by category_simp)⟩

variable {i : Functor A C} {j : Functor B C}

/-- Each represented source object has a chosen representative in the target. -/
structure Lifts (i : Functor A C) (j : Functor B C) where
  obj : A.Obj → B.Obj
  comparison : (a : A.Obj) → Iso C (j.obj (obj a)) (i.obj a)

abbrev Lifts.functor (l : Lifts i j) (hj : FullyFaithful j) : Functor A B where
  obj := l.obj
  map {a b} f := hj.preimage (C.comp (l.comparison a).hom (C.comp (i.map f) (l.comparison b).inv))
  map_id _ := hj.injective (by category_simp)
  map_comp _ _ := hj.injective (by category_simp)

theorem Lifts.map_formula (l : Lifts i j) (hj : FullyFaithful j) {a b} (f : A.Hom a b) :
    j.map ((l.functor hj).map f) =
      C.comp (l.comparison a).hom (C.comp (i.map f) (l.comparison b).inv) := hj.map_preimage _

/-- Both embeddings are full and faithful, hence the transported functor also is. -/
def Lifts.fullyFaithful (l : Lifts i j) (hi : FullyFaithful i) (hj : FullyFaithful j) :
    FullyFaithful (l.functor hj) where
  preimage {a b} g :=
    hi.preimage (C.comp (l.comparison a).inv (C.comp (j.map g) (l.comparison b).hom))
  map_preimage g := hj.injective (by
    rw [l.map_formula, hi.map_preimage, C.assoc, Iso.hom_inv_comp, C.assoc, Iso.hom_inv, C.comp_id])
  preimage_map f := hi.injective (by
    rw [hi.map_preimage, l.map_formula, C.assoc, Iso.inv_hom_comp, C.assoc, Iso.inv_hom, C.comp_id])

structure NaturalIso (F G : Functor A B) where
  app : (a : A.Obj) → Iso B (F.obj a) (G.obj a)
  naturality : ∀ {a b} (f : A.Hom a b),
    B.comp (F.map f) (app b).hom = B.comp (app a).hom (G.map f)

structure AdjointEquivalence (A B : Category) where
  forward : Functor A B
  backward : Functor B A
  unit : NaturalIso (Functor.id A) (forward.then backward)
  counit : NaturalIso (backward.then forward) (Functor.id B)
  triangle_forward : ∀ a, B.comp (forward.map (unit.app a).hom) (counit.app (forward.obj a)).hom =
    B.id (forward.obj a)
  triangle_backward : ∀ b, A.comp (unit.app (backward.obj b)).hom (backward.map (counit.app b).hom) =
    A.id (backward.obj b)

variable (l : Lifts i j) (r : Lifts j i) (hi : FullyFaithful i) (hj : FullyFaithful j)

def unitIso (a : A.Obj) : Iso A a (r.obj (l.obj a)) :=
  hi.liftIso (((r.comparison (l.obj a)).trans (l.comparison a)).symm)

def counitIso (b : B.Obj) : Iso B (l.obj (r.obj b)) b :=
  hj.liftIso ((l.comparison (r.obj b)).trans (r.comparison b))

@[simp] theorem map_unit (a : A.Obj) : i.map (unitIso l r hi a).hom =
    C.comp (l.comparison a).inv (r.comparison (l.obj a)).inv := hi.map_preimage _

@[simp] theorem map_counit (b : B.Obj) : j.map (counitIso l r hj b).hom =
    C.comp (l.comparison (r.obj b)).hom (r.comparison b).hom := hj.map_preimage _

def compare : AdjointEquivalence A B where
  forward := l.functor hj
  backward := r.functor hi
  unit := {
    app := unitIso l r hi
    naturality := fun {a b} f => by
      apply hi.injective
      change i.map (A.comp f (unitIso l r hi b).hom) =
        i.map (A.comp (unitIso l r hi a).hom ((r.functor hi).map ((l.functor hj).map f)))
      (simp [-eq_self, -iff_self, l.map_formula] <;> rfl) }
  counit := {
    app := counitIso l r hj
    naturality := fun {a b} f => by
      apply hj.injective
      change j.map (B.comp ((l.functor hj).map ((r.functor hi).map f)) (counitIso l r hj b).hom) =
        j.map (B.comp (counitIso l r hj a).hom f)
      (simp [-eq_self, -iff_self, r.map_formula] <;> rfl) }
  triangle_forward a := by
    apply hj.injective
    change j.map (B.comp ((l.functor hj).map (unitIso l r hi a).hom)
      (counitIso l r hj (l.obj a)).hom) = j.map (B.id _)
    category_simp
  triangle_backward b := by
    apply hi.injective
    change i.map (A.comp (unitIso l r hi (r.obj b)).hom
      ((r.functor hi).map (counitIso l r hj b).hom)) = i.map (A.id _)
    category_simp


/-- A sieve is a collection of arrows into a fixed object closed under precomposition. -/
structure Sieve (A : Category) (a : A.Obj) where
  mem : {s : A.Obj} → A.Hom s a → Prop
  down : ∀ {s t} (f : A.Hom s a) (g : A.Hom t s), mem f → mem (A.comp g f)

def Sieve.max (A : Category) (a : A.Obj) : Sieve A a :=
  ⟨fun _ => True, fun _ _ _ => trivial⟩

def Sieve.pull (S : Sieve A a) (k : A.Hom b a) : Sieve A b where
  mem f := S.mem (A.comp f k)
  down f g h := by simpa using S.down (A.comp f k) g h

def Sieve.trace (F : Functor A B) {a} (S : Sieve B (F.obj a)) : Sieve A a where
  mem f := S.mem (F.map f)
  down f g h := by simpa using S.down (F.map f) (F.map g) h

/-- The ambient sieve generated by a stage sieve. -/
def Sieve.generate (F : Functor A B) {a} (S : Sieve A a) : Sieve B (F.obj a) where
  mem {s} f := ∃ (t : A.Obj) (g : A.Hom t a) (h : B.Hom s (F.obj t)),
    S.mem g ∧ B.comp h (F.map g) = f
  down f g h := by
    obtain ⟨t, k, m, member, rfl⟩ := h
    exact ⟨t, k, B.comp g m, member, B.assoc ..⟩

theorem Sieve.trace_generate {F : Functor A B} (ff : FullyFaithful F) {a b}
    (S : Sieve A a) (f : A.Hom b a) : (S.generate F).mem (F.map f) ↔ S.mem f := by
  constructor
  · rintro ⟨t, g, h, member, factor⟩
    have eq : A.comp (ff.preimage h) g = f := ff.injective (by simpa using factor)
    exact eq ▸ S.down g (ff.preimage h) member
  · exact fun member => ⟨b, f, B.id _, member, B.id_comp _⟩

theorem Sieve.precomp_iso (S : Sieve A a) (e : Iso A b c) (f : A.Hom c a) :
    S.mem (A.comp e.hom f) ↔ S.mem f :=
  ⟨fun h => by simpa using S.down _ e.inv h, S.down f e.hom⟩

/-- The extensionality field spells out invariance under pointwise equal sieves.
It is redundant for extensional predicates, and lets these proofs avoid quotient axioms. -/
structure Topology (A : Category) where
  covers : {a : A.Obj} → Sieve A a → Prop
  congr : ∀ {a} (S T : Sieve A a),
    (∀ {s} (f : A.Hom s a), S.mem f ↔ T.mem f) → (covers S ↔ covers T)
  maximal : ∀ a, covers (Sieve.max A a)
  stable : ∀ {a b} (S : Sieve A a) (f : A.Hom b a), covers S → covers (S.pull f)
  transitive : ∀ {a} (S T : Sieve A a), covers S →
    (∀ {s} (f : A.Hom s a), S.mem f → covers (T.pull f)) → covers T

theorem Topology.iso_pull (J : Topology A) (S : Sieve A a) (e : Iso A b a) :
    J.covers (S.pull e.hom) ↔ J.covers S := by
  refine ⟨fun h => ?_, J.stable S e.hom⟩
  apply (J.congr ((S.pull e.hom).pull e.inv) S ?_).mp (J.stable _ e.inv h)
  intro s f
  change S.mem (A.comp (A.comp f e.inv) e.hom) ↔ S.mem f
  category_simp

def ExactTrace (F : Functor A B) (J : Topology A) (K : Topology B) : Prop :=
  ∀ a (S : Sieve B (F.obj a)), K.covers S ↔ J.covers (S.trace F)

theorem AdjointEquivalence.trace_backward (E : AdjointEquivalence A B)
    (J : Topology A) (K : Topology B) (h : ExactTrace E.forward J K) :
    ExactTrace E.backward K J := by
  intro b S
  let T := S.trace E.backward
  let e := E.counit.app b
  have base := h (E.backward.obj b) (T.pull e.hom)
  have same : J.covers ((T.pull e.hom).trace E.forward) ↔ J.covers S := by
    apply J.congr
    intro a f
    change S.mem (E.backward.map (B.comp (E.forward.map f) e.hom)) ↔ S.mem f
    let k := E.backward.map (B.comp (E.forward.map f) e.hom)
    have eq : A.comp (E.unit.app a).hom k = f := by
      have nat : A.comp (E.unit.app a).hom (E.backward.map (E.forward.map f)) =
          A.comp f (E.unit.app (E.backward.obj b)).hom := (E.unit.naturality f).symm
      dsimp [k, e]
      rw [E.backward.map_comp, ← A.assoc, nat, A.assoc, E.triangle_backward, A.comp_id]
    exact ((S.precomp_iso (E.unit.app a) k).symm).trans (eq ▸ Iff.rfl)
  exact same.symm.trans (base.symm.trans (K.iso_pull T e))

/-- Compare only ambient sieves. The left object is identified with its chosen
right representative via its comparison isomorphism. Both topologies are specified. -/
def AmbientCoverage (l : Lifts i j) (J : Topology A) (K : Topology B) : Prop :=
  ∀ a (S : Sieve C (i.obj a)), J.covers (S.trace i) ↔
    K.covers ((S.pull (l.comparison a).hom).trace j)

theorem Lifts.exactTrace (l : Lifts i j) (hj : FullyFaithful j)
    (J : Topology A) (K : Topology B) (h : AmbientCoverage l J K) :
    ExactTrace (l.functor hj) J K := by
  intro a S
  let R := S.generate j
  let P := R.pull (l.comparison a).inv
  have right : K.covers ((P.pull (l.comparison a).hom).trace j) ↔ K.covers S := by
    apply K.congr
    intro b f
    change R.mem (C.comp (C.comp (j.map f) (l.comparison a).hom) (l.comparison a).inv) ↔ S.mem f
    simpa using S.trace_generate hj f
  have left : J.covers (P.trace i) ↔ J.covers (S.trace (l.functor hj)) := by
    apply J.congr
    intro b f
    change R.mem (C.comp (i.map f) (l.comparison a).inv) ↔ S.mem ((l.functor hj).map f)
    apply Iff.trans _ (S.trace_generate hj ((l.functor hj).map f))
    rw [l.map_formula]
    exact (R.precomp_iso (l.comparison b) _).symm
  exact right.symm.trans ((h a P).symm.trans left)

/-- The ambient test is also necessary for this comparison. -/
theorem Lifts.ambientCoverage_iff (l : Lifts i j) (hj : FullyFaithful j)
    (J : Topology A) (K : Topology B) :
    AmbientCoverage l J K ↔ ExactTrace (l.functor hj) J K := by
  refine ⟨l.exactTrace hj J K, ?_⟩
  intro h a S
  let T := (S.pull (l.comparison a).hom).trace j
  refine (J.congr _ (T.trace (l.functor hj)) ?_).trans (h a T).symm
  intro b f
  change S.mem (i.map f) ↔ S.mem (C.comp (j.map ((l.functor hj).map f)) (l.comparison a).hom)
  rw [l.map_formula]
  simpa only [Category.assoc, Iso.inv_hom, Category.comp_id] using
    (S.precomp_iso (l.comparison b) (i.map f)).symm

structure SiteEquivalence (A B : Category) (J : Topology A) (K : Topology B) where
  equivalence : AdjointEquivalence A B
  forward_trace : ExactTrace equivalence.forward J K
  backward_trace : ExactTrace equivalence.backward K J

/-- The constructed comparison equivalence identifies the two Grothendieck
topologies on every sieve. The hypotheses require only object lifts, full
embeddings and covering tests in the common representation. -/
def compareSites (J : Topology A) (K : Topology B) (h : AmbientCoverage l J K) :
    SiteEquivalence A B J K where
  equivalence := compare l r hi hj
  forward_trace := l.exactTrace hj J K h
  backward_trace := (compare l r hi hj).trace_backward J K (l.exactTrace hj J K h)

/-- The object classes use isomorphisms, including in categories containing
noninvertible morphisms. The isomorphism relation is already an equivalence. -/
abbrev IsoClass (A : Category) := Quot (fun a b : A.Obj => Nonempty (Iso A a b))

def Functor.onClasses (F : Functor A B) : IsoClass A → IsoClass B :=
  Quot.lift (fun a => Quot.mk _ (F.obj a))
    (fun _ _ ⟨e⟩ => Quot.sound ⟨F.mapIso e⟩)

theorem AdjointEquivalence.classes_left (E : AdjointEquivalence A B) (c : IsoClass A) :
    E.backward.onClasses (E.forward.onClasses c) = c := by
  induction c using Quot.ind with
  | mk a => exact Quot.sound ⟨(E.unit.app a).symm⟩

theorem AdjointEquivalence.classes_right (E : AdjointEquivalence A B) (c : IsoClass B) :
    E.forward.onClasses (E.backward.onClasses c) = c := by
  induction c using Quot.ind with
  | mk b => exact Quot.sound ⟨E.counit.app b⟩

/-- A cardinal obstruction can be supplied as failure of an injection on classes.
It obstructs every equivalence, including those unrelated to the chosen embeddings. -/
theorem noEquivalence_of_classes (h : ∀ f : IsoClass B → IsoClass A, ¬ Function.Injective f) :
    ¬ Nonempty (AdjointEquivalence A B) := by
  rintro ⟨E⟩
  apply h E.backward.onClasses
  intro c d eq
  have eq' := congrArg E.forward.onClasses eq
  exact (E.classes_right c).symm.trans (eq'.trans (E.classes_right d))

#print axioms Lifts.fullyFaithful
#print axioms compare
#print axioms Lifts.ambientCoverage_iff
#print axioms compareSites
#print axioms noEquivalence_of_classes

end MSFS.BoundedStageSites
