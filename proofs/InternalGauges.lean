import ExternalGauges

/-! Connect the unlocalized adjunction test (including both colimit obligations)
to the reach-order test. The internal-gauge hypothesis supplies an actual
inverse for each marked map. No search for an inverse is part of the proof. -/
namespace MSFS.InternalGauges
open BoundedStageSites MarkedSiteLifting SiteColimits SiteCoverage UniversalCounit ExternalGauges

universe u v w z i j p q
variable {A : Category.{u,v}} {B : Category.{w,z}}
    {M : Marking A} {N : Marking B} {J : Topology A} {K : Topology B}

structure Internal (M : Marking A) where
  inv : ∀ {x y} (f : A.Hom x y), M.marked f → A.Hom y x
  left : ∀ {x y} (f : A.Hom x y) (m : M.marked f), A.comp f (inv f m) = A.id _
  right : ∀ {x y} (f : A.Hom x y) (m : M.marked f), A.comp (inv f m) f = A.id _

def Internal.iso (m : Internal M) {x y} (f : A.Hom x y) (t : M.marked f) : Iso A x y :=
  ⟨f, m.inv f t, m.left f t, m.right f t⟩

theorem internal_iff (m : Internal M) (n : Internal N) (indices : Category.{i,j} → Prop) :
    (∃ L, Idem4 (@M.marked) (@N.marked) J K indices L) ↔
      Nonempty (MarkedEquivalence M N J K) := by
  constructor
  · rintro ⟨L, e, unit, counit, tests, _⟩
    let d : AdjointEquivalence A B :=
      ⟨L, e.right, ⟨fun x => m.iso _ (unit x), e.natural_unit⟩,
        ⟨fun y => n.iso _ (counit y), e.natural_counit⟩, e.triangle_left, e.triangle_right⟩
    obtain ⟨g, h, f, b, _⟩ := tests
    have t : ExactTrace d.forward J K := (covers_iff d).mp ⟨f,b⟩
    exact ⟨⟨⟨d,t,d.trace_backward J K t⟩,g,h⟩⟩
  · rintro ⟨e⟩
    let d := e.equivalence
    let ad : Adjunction d.forward :=
      ⟨d.backward, fun x => (d.unit.app x).hom, fun y => (d.counit.app y).hom,
        d.unit.naturality, d.counit.naturality, d.triangle_forward, d.triangle_backward⟩
    have cov := (covers_iff d).mpr e.forward_trace
    exact ⟨d.forward, ad, e.marked_components.1, e.marked_components.2,
      ⟨e.forward_preserves, e.backward_preserves, cov.1, cov.2,
        fun I _ => (both_preserve e I).2⟩, fun I _ => (both_preserve e I).1⟩

theorem idem4_iff_lift (m : Internal M) (n : Internal N) (indices : Category.{i,j} → Prop)
    (a : Skeletal A) (b : Skeletal B) {P : Type p} {Q : Type q}
    (R : ReachOrder A P) (S : ReachOrder B Q) :
    (∃ L, Idem4 (@M.marked) (@N.marked) J K indices L) ↔
    ∃ (d : ReachIso R S) (F : SkeletonLift M N J K),
      ∀ x, S.cls (F.forward.obj x) = d.send (R.cls x) :=
  (internal_iff m n indices).trans (marked_site_criterion a b R S)

#print axioms internal_iff
#print axioms idem4_iff_lift
end MSFS.InternalGauges
