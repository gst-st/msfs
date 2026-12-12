import MarkedSiteLifting

/-! Transfer of existing colimits along the two functors constructed in
the marked-site criterion. The indexing category and the diagram are
arbitrary. There are no assumptions on colimits of the target. -/
namespace MSFS.SiteColimits
open BoundedStageSites MarkedSiteLifting

universe u v w z i j
variable {A : Category.{u,v}} {B : Category.{w,z}} {I : Category.{i,j}}

structure Cocone (D : Functor I A) where
  vertex : A.Obj
  leg : ∀ i, A.Hom (D.obj i) vertex
  commutes : ∀ {i j} (k : I.Hom i j), A.comp (D.map k) (leg j) = leg i

variable {D : Functor I A}

abbrev Cocone.map (s : Cocone D) (F : Functor A B) : Cocone (D.then F) where
  vertex := F.obj s.vertex
  leg i := F.map (s.leg i)
  commutes k := by
    change B.comp (F.map (D.map k)) _ = _
    rw [← F.map_comp, s.commutes]

def IsColimit (s : Cocone D) : Prop :=
  ∀ t : Cocone D, ∃ f : A.Hom s.vertex t.vertex,
    (∀ i, A.comp (s.leg i) f = t.leg i) ∧
    ∀ g : A.Hom s.vertex t.vertex, (∀ i, A.comp (s.leg i) g = t.leg i) → g = f

/-- Transport a target cocone to a chosen preimage of its vertex using
the inverse of each hom bijection. -/
abbrev pullCocone (F : Functor A B) (H : FullyFaithful F)
    (t : Cocone (D.then F)) (a : A.Obj) (e : Iso B (F.obj a) t.vertex) : Cocone D where
  vertex := a
  leg i := H.preimage (B.comp (t.leg i) e.inv)
  commutes := by
    intro i j k
    apply H.injective
    rw [F.map_comp, H.map_preimage, H.map_preimage, ← B.assoc]
    exact congrArg (fun h => B.comp h e.inv) (t.commutes k)

/-- Full faithfulness and essential surjectivity give the universal
factorization for every target cocone, including the uniqueness clause. -/
theorem preserves (F : Functor A B) (H : FullyFaithful F)
    (R : Lifts (Functor.id B) F) (s : Cocone D) (hs : IsColimit s) :
    IsColimit (s.map F) := by
  intro t
  let e : Iso B (F.obj (R.obj t.vertex)) t.vertex := R.comparison t.vertex
  let q := pullCocone F H t _ e
  obtain ⟨f, fact, unique⟩ := hs q
  refine ⟨B.comp (F.map f) e.hom, ?_, ?_⟩
  · intro i
    change B.comp (F.map (s.leg i)) _ = _
    rw [← B.assoc, ← F.map_comp, fact]
    change B.comp (F.map (H.preimage (B.comp (t.leg i) e.inv))) e.hom = _
    rw [H.map_preimage, B.assoc, e.inv_hom, B.comp_id]
  · intro g hg
    let h : A.Hom s.vertex q.vertex := H.preimage (B.comp g e.inv)
    have lift : F.map h = B.comp g e.inv := H.map_preimage _
    have hf : h = f := by
      apply unique
      intro i
      apply H.injective
      rw [F.map_comp, lift, ← B.assoc]
      change B.comp (B.comp ((s.map F).leg i) g) e.inv =
        F.map (H.preimage (B.comp (t.leg i) e.inv))
      rw [hg, H.map_preimage]
    rw [← hf, lift, B.assoc, e.inv_hom, B.comp_id]

/-- Recover the inverse of the action of the backward functor on arrows
by conjugation with the counit. -/
def backwardFull (E : AdjointEquivalence A B) : FullyFaithful E.backward where
  preimage {a b} h := B.comp (E.counit.app a).inv (B.comp (E.forward.map h) (E.counit.app b).hom)
  map_preimage := by
    intro a b h
    have inverse (x : B.Obj) : E.backward.map (E.counit.app x).inv =
        (E.unit.app (E.backward.obj x)).hom := by
      have right : A.comp (E.backward.map (E.counit.app x).hom)
          (E.backward.map (E.counit.app x).inv) = A.id _ := by
        rw [← E.backward.map_comp, Iso.hom_inv, E.backward.map_id]
      rw [← A.id_comp (E.backward.map (E.counit.app x).inv), ← E.triangle_backward x,
        A.assoc, right, A.comp_id]
    have nat : A.comp (E.unit.app (E.backward.obj a)).hom
        (E.backward.map (E.forward.map h)) = A.comp h (E.unit.app (E.backward.obj b)).hom :=
      (E.unit.naturality h).symm
    rw [E.backward.map_comp, E.backward.map_comp, inverse, ← A.assoc, nat, A.assoc,
      E.triangle_backward, A.comp_id]
  preimage_map := by
    intro a b f
    have nat : B.comp (E.forward.map (E.backward.map f)) (E.counit.app b).hom =
        B.comp (E.counit.app a).hom f := E.counit.naturality f
    rw [nat, Iso.inv_hom_comp]

variable {M : Marking A} {N : Marking B} {J : Topology A} {K : Topology B}

theorem both_preserve (E : MarkedEquivalence M N J K) (I : Category.{i,j}) :
    (∀ (D : Functor I A) (s : Cocone D), IsColimit s → IsColimit (s.map E.equivalence.forward)) ∧
    (∀ (D : Functor I B) (s : Cocone D), IsColimit s → IsColimit (s.map E.equivalence.backward)) :=
  ⟨fun _ => preserves _ E.lift.homs E.lift.representatives,
   fun _ => preserves _ (backwardFull E.equivalence)
      ⟨E.equivalence.forward.obj, fun a => (E.equivalence.unit.app a).symm⟩⟩

#print axioms preserves
#print axioms both_preserve
end MSFS.SiteColimits
