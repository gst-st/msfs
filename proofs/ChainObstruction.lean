import SiteColimits

/-!
Absence of a colimit detected by upper sets. The paper realizes the indices
by an ordinal without a last element and the probes by a point and a two-step
chain over a fixed label. Relative presentability and the admissibility of
these classifiers are external to this ordinary categorical argument.
-/
namespace MSFS.ChainObstruction
open BoundedStageSites SiteColimits

universe u v w z i j p
variable {C : Category.{u,v}} {B : Category.{w,z}} {I : Category.{i,j}}

/-- Arrows to T are upper sets decorated by an arrow to P. The readout is
a predicate, so no decision procedure for reachability is required. -/
structure Probes (C : Category) where
  pos : C.Obj → Type p
  le : {X : C.Obj} → pos X → pos X → Prop
  refl : ∀ {X} (x : pos X), le x x
  trans : ∀ {X} {x y z : pos X}, le x y → le y z → le x z
  act : {X Y : C.Obj} → C.Hom X Y → pos X → pos Y
  P : C.Obj
  T : C.Obj
  forget : C.Hom T P
  read : {X : C.Obj} → C.Hom X T → pos X → Prop
  mono : ∀ {X} (f : C.Hom X T) {x y}, le x y → read f x → read f y
  restrict : ∀ {X Y} (f : C.Hom X Y) (g : C.Hom Y T) x,
    read (C.comp f g) x ↔ read g (act f x)
  lift : ∀ {X} (_ : C.Hom X P) (U : pos X → Prop),
    (∀ {x y}, le x y → U x → U y) → C.Hom X T
  erase : ∀ {X} (a : C.Hom X P) U h, C.comp (lift a U h) forget = a
  value : ∀ {X} (a : C.Hom X P) U h x, read (lift a U h) x ↔ U x
  ext : ∀ {X} {f g : C.Hom X T}, C.comp f forget = C.comp g forget →
    (∀ x, read f x ↔ read g x) → f = g

/-- Each position of a stage has an index below that stage, with its own
index attained. Transition maps preserve indices. No colimit data enter. -/
structure Segments (D : Functor I C) (Q : Probes C) where
  beyond : ∀ i : I.Obj, ∃ j, ¬ Nonempty (I.Hom j i)
  label : ∀ i, C.Hom (D.obj i) Q.P
  compatible : ∀ {i j} (k : I.Hom i j), C.comp (D.map k) (label j) = label i
  rank : ∀ i, Q.pos (D.obj i) → I.Obj
  below : ∀ i x, I.Hom (rank i x) i
  top : ∀ i, Q.pos (D.obj i)
  attained : ∀ i, rank i (top i) = i
  monotone : ∀ i {x y}, Q.le x y → I.Hom (rank i x) (rank i y)
  keep : ∀ {i j} (k : I.Hom i j) x, rank j (Q.act (D.map k) x) = rank i x

variable {D : Functor I C} {Q : Probes.{p} C} (s : Segments D Q)

/-- A coherent cocone of tests for every threshold, including those lying
strictly beyond the stage where a given comparison is tested. -/
abbrev threshold (t : I.Obj) : Cocone D where
  vertex := Q.T
  leg i := Q.lift (s.label i) (fun x => Nonempty (I.Hom t (s.rank i x)))
    (fun h ⟨k⟩ => ⟨I.comp k (s.monotone i h)⟩)
  commutes := by
    intro i j k
    apply Q.ext
    · rw [C.assoc, Q.erase, Q.erase, s.compatible]
    intro x
    refine (Q.restrict _ _ _).trans ((Q.value _ _ _ _).trans ?_)
    refine Iff.trans ?_ (Q.value _ _ _ _).symm
    rw [s.keep]

def Bounded (I : Category) (Q : Probes C) : Prop :=
  ∀ (X : C.Obj) (v : I.Obj → Q.pos X), ∃ z, ∀ i, Q.le (v i) z

include s

/-- If all threshold cocones factor, a bound of the top images has no
path to any position in any leg. -/
theorem missed (a : Cocone D) (univ : IsColimit a) {z : Q.pos a.vertex}
    (upper : ∀ i, Q.le (Q.act (a.leg i) (s.top i)) z)
    (i : I.Obj) (x : Q.pos (D.obj i)) : ¬ Q.le z (Q.act (a.leg i) x) := by
  intro back
  obtain ⟨j, no⟩ := s.beyond i
  obtain ⟨f, fact, _⟩ := univ (threshold s j)
  have readAt (k : I.Obj) (y : Q.pos (D.obj k)) :
      Q.read f (Q.act (a.leg k) y) ↔ Nonempty (I.Hom j (s.rank k y)) := by
    refine (Q.restrict (a.leg k) f y).symm.trans ?_
    rw [fact]
    exact Q.value _ _ _ _
  have peak := (readAt j (s.top j)).mpr (by rw [s.attained]; exact ⟨I.id j⟩)
  obtain ⟨leg⟩ := (readAt i x).mp (Q.mono f (Q.trans (upper j) back) peak)
  exact no ⟨I.comp leg (s.below i x)⟩

/-- The principal upper set of the bound and the empty set have the same
restriction to every leg, even with their point decorations retained. -/
theorem no_colimit (bound : Bounded I Q) (a : Cocone D) : ¬ IsColimit a := by
  intro univ
  obtain ⟨p, _, _⟩ := univ ⟨Q.P, s.label, s.compatible⟩
  obtain ⟨z, upper⟩ := bound a.vertex (fun i => Q.act (a.leg i) (s.top i))
  let bottom := Q.lift p (fun _ => False) (fun _ h => h)
  let principal := Q.lift p (Q.le z) (fun h k => Q.trans k h)
  let t : Cocone D := ⟨Q.T, fun i => C.comp (a.leg i) bottom, by
    intro i j k
    rw [← C.assoc, a.commutes]⟩
  obtain ⟨f, _, unique⟩ := univ t
  have same : principal = bottom := by
    refine (unique principal ?_).trans (unique bottom (fun _ => rfl)).symm
    intro i
    apply Q.ext
    · change C.comp (C.comp _ principal) Q.forget = C.comp (C.comp _ bottom) Q.forget
      unfold principal bottom
      rw [C.assoc, C.assoc, Q.erase, Q.erase]
    intro x
    change Q.read (C.comp _ principal) x ↔ Q.read (C.comp _ bottom) x
    unfold principal bottom
    refine (Q.restrict _ _ _).trans ((Q.value _ _ _ _).trans ?_)
    refine Iff.trans ?_ ((Q.restrict _ _ _).trans (Q.value _ _ _ _)).symm
    exact ⟨missed s a univ upper i x, False.elim⟩
  have inside : Q.read principal z := (Q.value _ _ _ _).mpr (Q.refl z)
  rw [same] at inside
  exact (Q.value _ _ _ _).mp inside

omit s in
/-- A colimit in the target can be lifted when its vertex lifts and the
comparison functor is fully faithful. -/
theorem reflect (F : Functor C B) (H : FullyFaithful F)
    (t : Cocone (D.then F)) (a : C.Obj) (e : Iso B (F.obj a) t.vertex)
    (ht : IsColimit t) : IsColimit (pullCocone F H t a e) := by
  let q := pullCocone F H t a e
  have lift (i : I.Obj) : F.map (q.leg i) = B.comp (t.leg i) e.inv := H.map_preimage _
  intro r
  obtain ⟨f, fact, unique⟩ := ht (r.map F)
  refine ⟨H.preimage (B.comp e.hom f), ?_, ?_⟩
  · intro i
    apply H.injective
    change F.map (C.comp (q.leg i) _) = _
    rw [F.map_comp, lift, H.map_preimage, B.assoc, Iso.inv_hom_comp]
    exact fact i
  · intro g hg
    have eq : B.comp e.inv (F.map g) = f := by
      apply unique
      intro i
      rw [← B.assoc, ← lift, ← F.map_comp]
      exact congrArg F.map (hg i)
    apply H.injective
    rw [H.map_preimage, ← eq, Iso.hom_inv_comp]

/-- An equivalence would require at least this particular diagram on the
other side to lack a colimit too. -/
theorem transferred (bound : Bounded I Q) (E : AdjointEquivalence B C)
    (t : Cocone (D.then E.backward)) : ¬ IsColimit t := by
  intro ht
  exact no_colimit s bound _ (reflect E.backward (backwardFull E) t
    (E.forward.obj t.vertex) (E.unit.app t.vertex).symm ht)

theorem no_equivalence (bound : Bounded I Q)
    (complete : ∀ F : Functor I B, ∃ t : Cocone F, IsColimit t) :
    ¬ Nonempty (AdjointEquivalence B C) := by
  rintro ⟨E⟩
  obtain ⟨t, ht⟩ := complete (D.then E.backward)
  exact transferred s bound E t ht

#print axioms threshold
#print axioms missed
#print axioms no_colimit
#print axioms reflect
#print axioms transferred
#print axioms no_equivalence

end MSFS.ChainObstruction
