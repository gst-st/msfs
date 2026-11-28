import RawDescentRelation

/-! Set-valued and order-sensitive classifiers on point probes. We construct
the point topology and its sheafification on the same category, presheaf,
and local-bijection interfaces as the general descent comparison. -/
namespace MSFS.PointProbeValues

open BoundedStageSites RebuiltPowersetDescent RawDescentRelation

universe u v w z x y
variable (C : Category.{u,v}) (P : C.Obj)

/-- Covering means that the sieve contains every arrow from the point. -/
def pointTopology : Topology C where
  covers S := ∀ p : C.Hom P _, S.mem p
  congr _ _ eq := ⟨fun h p => (eq p).mp (h p), fun h p => (eq p).mpr (h p)⟩
  maximal _ _ := trivial
  stable _ f h p := h (C.comp p f)
  transitive _ T r s p := by
    have mem : T.mem (C.comp (C.id P) p) := s p (r p) (C.id P)
    simpa only [C.id_comp] using mem

def TrivialEnd := ∀ k : C.Hom P P, k = C.id P

/-- Sections with values in A on the points of a chart. -/
def pointSections (A : Type w) : Sections C where
  Obj X := C.Hom P X → A
  res f s p := s (C.comp p f)
  res_id _ s := funext fun p => congrArg s (C.comp_id p)
  res_comp f g s := funext fun p => congrArg s (C.assoc p f g).symm

/-- Compatible data on any covering sieve. -/
structure SieveFamily {X} (S : Sieve C X) (A : Type w) where
  val : ∀ {T} (f : C.Hom T X), S.mem f → (pointSections C P A).Obj T
  agree : ∀ {T V} (f : C.Hom T X) (hf : S.mem f) (g : C.Hom V T) (p : C.Hom P V),
    val (C.comp g f) (S.down f g hf) p = val f hf (C.comp p g)

def Matches {X A} {S : Sieve C X} (m : SieveFamily C P S A) (s : (pointSections C P A).Obj X) :=
  ∀ {T} (f : C.Hom T X) (hf : S.mem f) (p : C.Hom P T), s (C.comp p f) = m.val f hf p

theorem point_sections_glue {X A} {S : Sieve C X} (cover : (pointTopology C P).covers S)
    (m : SieveFamily C P S A) :
    ∃ s, Matches C P m s ∧ ∀ t, Matches C P m t → t = s := by
  let s : (pointSections C P A).Obj X := fun p => m.val p (cover p) (C.id P)
  refine ⟨s, ?_, ?_⟩
  · intro T f hf p
    simpa only [s, C.id_comp] using m.agree f hf p (C.id P)
  · intro t ht
    funext p
    simpa only [s, C.id_comp] using ht p (cover p) (C.id P)

def pointUnit (F : Sections C) : SectionMap F (pointSections C P (F.Obj P)) where
  app _ x p := F.res p x
  natural f x := funext fun p => F.res_comp p f x

theorem unit_locally_onto (rigid : TrivialEnd C P) (F : Sections C) :
    LocallySurjective (pointTopology C P) (pointUnit C P F) := by
  intro X s
  let lifts : Sieve C X :=
    { mem := fun {T} f => ∃ h : F.Obj T,
        (pointUnit C P F).app T h = (pointSections C P (F.Obj P)).res f s
      down := by
        rintro T V f g ⟨h, hh⟩
        refine ⟨F.res g h, ?_⟩
        rw [← (pointUnit C P F).natural, hh, ← (pointSections C P (F.Obj P)).res_comp] }
  refine ⟨lifts, ?_, fun _ h => h⟩
  intro p
  refine ⟨s p, ?_⟩
  funext k
  change F.res k (s p) = s (C.comp k p)
  rw [rigid k, F.res_id, C.id_comp]

theorem unit_locally_injective (F : Sections C) :
    LocallyInjective (pointTopology C P) (pointUnit C P F) := by
  intro X x y eq
  let equalOn : Sieve C X :=
    { mem := fun f => F.res f x = F.res f y
      down := by
        intro T V f g h
        rw [F.res_comp, F.res_comp, h] }
  exact ⟨equalOn, fun p => congrFun eq p, fun _ h => h⟩

private def onValues {F G : Sections C} (phi : F.Obj P → G.Obj P) :
    SectionMap (pointSections C P (F.Obj P)) (pointSections C P (G.Obj P)) :=
  ⟨fun _ s p => phi (s p), fun _ _ => rfl⟩

/-- Concrete sheafification for all set presheaves on the point topology
when the distinguished point has trivial endomorphisms. The local inverse
is obtained by taking the inverse at P and postcomposing on all charts. -/
noncomputable def pointSheafification (rigid : TrivialEnd C P) :
    Sheafification.{u,v,max v w} (pointTopology C P) where
  complete F := pointSections C P (F.Obj P)
  unit F := pointUnit C P F
  maps p := onValues C P (F := _) (G := _) (p.app P)
  unit_natural p _ x := funext fun k => (p.natural k x).symm
  unit_surj := unit_locally_onto C P rigid
  unit_inj := unit_locally_injective C P
  inverse := by
    intro F G m onto inj
    have point_id (S : Sieve C P) (h : (pointTopology C P).covers S) : S.mem (C.id P) := h (C.id P)
    have actual : ∀ (y : G.Obj P), ∃ x : F.Obj P, m.app P x = y := by
      intro y
      obtain ⟨x,h⟩ := locally_at_identity point_id (onto P y)
      exact ⟨x, h.trans (G.res_id P y)⟩
    have one : Function.Injective (m.app P) := by
      intro x y h
      have e := locally_at_identity point_id (inj P x y h)
      exact (F.res_id P x).symm.trans (e.trans (F.res_id P y))
    let back (y : G.Obj P) := Classical.choose (actual y)
    have right (y : G.Obj P) : m.app P (back y) = y := Classical.choose_spec (actual y)
    refine ⟨onValues C P (F := G) (G := F) back, ?_, ?_⟩
    · intro X x
      exact funext fun k => one (right (m.app P (x k)))
    · intro X y
      exact funext fun k => right (y k)

structure Relabel (A : Type w) (B : Type z) where
  send : A → B
  back : B → A
  left : ∀ a, back (send a) = a
  right : ∀ b, send (back b) = b

private theorem constAtPoint (rigid : TrivialEnd C P) {V : Type w} (h : C.Hom P P → V) :
    (fun _ : C.Hom P P => h (C.id P)) = h := funext fun k => congrArg h (rigid k).symm

theorem point_sheaves_iso_iff (rigid : TrivialEnd C P) (A : Type w) (B : Type z) :
    Nonempty (SectionIso (pointSections C P A) (pointSections C P B)) ↔ Nonempty (Relabel A B) := by
  constructor
  · rintro ⟨e⟩
    refine ⟨⟨fun a => e.hom.app P (fun _ => a) (C.id P),
             fun b => e.inv.app P (fun _ => b) (C.id P), ?_, ?_⟩⟩
    · intro a
      rw [constAtPoint C P rigid (e.hom.app P (fun _ => a))]
      exact congrFun (e.left P (fun _ => a)) (C.id P)
    · intro b
      rw [constAtPoint C P rigid (e.inv.app P (fun _ => b))]
      exact congrFun (e.right P (fun _ => b)) (C.id P)
  · rintro ⟨e⟩
    exact ⟨⟨⟨fun _ s p => e.send (s p), fun _ _ => rfl⟩,
            ⟨fun _ t p => e.back (t p), fun _ _ => rfl⟩,
            fun _ s => funext fun p => e.left (s p), fun _ t => funext fun p => e.right (t p)⟩⟩

theorem completed_representables_iso_iff (rigid : TrivialEnd C P) (X Y : C.Obj) :
    Nonempty (SectionIso ((pointSheafification.{u,v,0} C P rigid).complete (represented C X))
      ((pointSheafification.{u,v,0} C P rigid).complete (represented C Y))) ↔
      Nonempty (Relabel (C.Hom P X) (C.Hom P Y)) := point_sheaves_iso_iff C P rigid _ _

/-- On the point topology the general raw-arrow test reduces to one
bijection, using the concrete sheafification constructed above. -/
theorem raw_relation_iff_point_bijection (rigid : TrivialEnd C P) (X Y : C.Obj) :
    (∃ r : Relation (represented C X) (represented C Y), IsMatching (pointTopology C P) r) ↔
      Nonempty (Relabel (C.Hom P X) (C.Hom P Y)) :=
  (represented_iso_iff_raw_relation (pointSheafification.{u,v,0} C P rigid) X Y).symm.trans
    (completed_representables_iso_iff C P rigid X Y)

/-- Point maps into a constant powerset classifier carry both a subset and
a choice of comparison automorphism. Precomposition acts transitively on
the latter factor. An equivariant bijection gives a bijection of subsets
even when the comparison group is infinite. -/
def orbitRelabel {A : Type u} {B : Type v} {G : Type w}
    (g₀ : G) (act : G → G → G) (transitive : ∀ g h, ∃ k, act g k = h)
    (E : Relabel (A × G) (B × G))
    (equivariant : ∀ a g k, E.send (a, act g k) =
      ((E.send (a, g)).1, act (E.send (a, g)).2 k)) : Relabel A B := by
  have forward (a : A) (g h : G) : (E.send (a,g)).1 = (E.send (a,h)).1 := by
    obtain ⟨k, rfl⟩ := transitive g h
    exact (congrArg Prod.fst (equivariant a g k)).symm
  have backward (b : B) (g h : G) : (E.back (b,g)).1 = (E.back (b,h)).1 := by
    obtain ⟨k, rfl⟩ := transitive g h
    obtain ⟨a,t,pre⟩ : ∃ a t, E.back (b,g) = (a,t) := ⟨_,_,rfl⟩
    have at_g : E.send (a,t) = (b,g) := pre ▸ E.right (b,g)
    have at_h : E.send (a,act t k) = (b,act g k) := by rw [equivariant, at_g]
    rw [pre, ← at_h, E.left]
  refine ⟨fun a => (E.send (a,g₀)).1, fun b => (E.back (b,g₀)).1, ?_, ?_⟩
  · intro a
    exact (backward _ g₀ (E.send (a,g₀)).2).trans (congrArg Prod.fst (E.left (a,g₀)))
  · intro b
    exact (forward _ g₀ (E.back (b,g₀)).2).trans (congrArg Prod.fst (E.right (b,g₀)))

/-- In a regular limit bound, any family indexed by a smaller base is
bounded. A cofinal visible invariant constant on each completed label
therefore prevents an injection of the completed labels into that base. -/
theorem cofinal_image_no_small_code {I : Type u} {V : Type v} {D : Type w} {B : Type z}
    (above : V → V → Prop) (v₀ : V) (value : I → V) (label : I → D)
    (bounded : ∀ f : B → V, ∃ t, ∀ b, ¬ above t (f b))
    (cofinal : ∀ t, ∃ i, above t (value i))
    (visible : ∀ i j, label i = label j → value i = value j) :
    ∀ code : D → B, ¬ (∀ a b, code a = code b → a = b) := by
  classical
  intro code inj
  let valAt (b : B) : V := if h : ∃ i, code (label i) = b then value (Classical.choose h) else v₀
  have hit (i : I) : valAt (code (label i)) = value i := by
    have h : ∃ j, code (label j) = code (label i) := ⟨i, rfl⟩
    simp only [valAt, dite_eq_left h]
    exact visible _ _ (inj _ _ (Classical.choose_spec h))
  obtain ⟨t, ht⟩ := bounded valAt
  obtain ⟨i, hi⟩ := cofinal t
  exact ht (code (label i)) ((hit i).symm ▸ hi)

/-- Apply the visible cofinal invariant to the actual comparison of
stages. The second-stage label type may contain labels outside this family. -/
theorem no_comparison_of_cofinal_values {I : Type u} {V : Type v} {X : Type x} {B : Type w}
    {Y : Type y} {D : Type z}
    (S : RestrictedMinima.Stage X B) (T : RestrictedMinima.Stage Y D)
    (above : V → V → Prop) (v₀ : V) (value : I → V) (label : I → D)
    (bounded : ∀ f : B → V, ∃ t, ∀ b, ¬ above t (f b))
    (cofinal : ∀ t, ∃ i, above t (value i))
    (visible : ∀ i j, label i = label j → value i = value j) :
    ¬ Nonempty (RestrictedMinima.Comparison S T) :=
  RestrictedMinima.no_comparison_of_no_injection
    (cofinal_image_no_small_code above v₀ value label bounded cofinal visible)

open MSFS.RestrictedMinima.Powerset

/-- At reachability level, the groupoid of comparison choices is represented
by its connected-component type G. Every component retains the powerset
order with every inclusion, including its bottom-to-element arrows. -/
abbrev Fibre (I : Type u) (G : Type v) := (I → Prop) × G
def Reach {I G} (x y : Fibre I G) := Sub x.1 y.1 ∧ x.2 = y.2
structure FibreComparison (I : Type u) (G : Type v) (J : Type w) (H : Type z) where
  send : Fibre I G → Fibre J H
  back : Fibre J H → Fibre I G
  forward : ∀ {x y}, Reach x y → Reach (send x) (send y)
  reverse : ∀ {x y}, Reach x y → Reach (back x) (back y)
  unit : ∀ x, back (send x) = x
  counit : ∀ y, send (back y) = y

/-- One fibre equivalence, possibly permuting the connected components of
the comparison groupoid, determines an order isomorphism on a component. -/
def visibleOrder {I G J H} (E : FibreComparison I G J H) (g : G) : OrderIso I J := by
  let h := (E.send (fun _ => False, g)).2
  have toComp (p : I → Prop) : (E.send (p, g)).2 = h :=
    (E.forward (x := (fun _ => False, g)) (y := (p, g)) ⟨fun _ hp => hp.elim, rfl⟩).2.symm
  have backComp (q : J → Prop) : (E.back (q, h)).2 = g := by
    have bottom (v : J → Prop) : (E.back (fun _ => False, h)).2 = (E.back (v, h)).2 :=
      (E.reverse (x := (fun _ => False, h)) (y := (v, h)) ⟨fun _ hv => hv.elim, rfl⟩).2
    have tag := congrArg Prod.snd (E.unit (fun _ => False, g))
    exact (bottom q).symm.trans ((bottom (E.send (fun _ => False, g)).1).trans tag)
  refine ⟨fun p => (E.send (p,g)).1, fun q => (E.back (q,h)).1,
    fun {p q} sub => (E.forward (x := (p,g)) (y := (q,g)) ⟨sub, rfl⟩).1,
    fun {p q} sub => (E.reverse (x := (p,h)) (y := (q,h)) ⟨sub, rfl⟩).1, ?_, ?_⟩
  · intro p i
    have pair : ((E.send (p,g)).1,h) = E.send (p,g) := Prod.ext rfl (toComp p).symm
    rw [pair, E.unit]
  · intro q j
    have pair : ((E.back (q,h)).1,g) = E.back (q,h) := Prod.ext rfl (backComp q).symm
    rw [pair, E.counit]

theorem visible_indices {I G J H} (E : FibreComparison I G J H) (g : G) :
    (∃ f : I → J, ∀ a b, f a = f b → a = b) ∧ (∃ f : J → I, ∀ a b, f a = f b → a = b) :=
  ⟨(visibleOrder E g).atom_index_injection, (visibleOrder E g).symm.atom_index_injection⟩

#print axioms point_sections_glue
#print axioms pointSheafification
#print axioms completed_representables_iso_iff
#print axioms orbitRelabel
#print axioms raw_relation_iff_point_bijection
#print axioms no_comparison_of_cofinal_values
#print axioms visible_indices

end MSFS.PointProbeValues
