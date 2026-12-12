import BoundedStageSites

/-! MSFS: exact lifting on ordinary marked sites. In the site equivalence
the two functors separately preserve marked arrows. On the lifting side
only the forward action is tested, together with a chosen representative
of each target object. All comparisons of sieves are over the raw site. -/
namespace MSFS.MarkedSiteLifting
open BoundedStageSites

universe u v w z i j

variable {A : Category.{u,v}} {B : Category.{w,z}}

structure Marking (C : Category) where
  marked : {a b : C.Obj} → C.Hom a b → Prop
  iso : ∀ {a b} (e : Iso C a b), marked e.hom
  transport : ∀ {a b c d} (e : Iso C a b) (f : C.Hom b c) (k : Iso C c d),
    marked f → marked (C.comp e.hom (C.comp f k.hom))

variable {M : Marking A} {N : Marking B} {J : Topology A} {K : Topology B}

def Preserves (F : Functor A B) (M : Marking A) (N : Marking B) : Prop :=
  ∀ {a b} (f : A.Hom a b), M.marked f → N.marked (F.map f)

def ExactMarks (F : Functor A B) (M : Marking A) (N : Marking B) : Prop :=
  ∀ {a b} (f : A.Hom a b), M.marked f ↔ N.marked (F.map f)

/-- Unit and counit are already isomorphisms. Their marking follows from
the field 'iso' of the two markings. -/
structure MarkedEquivalence (M : Marking A) (N : Marking B)
    (J : Topology A) (K : Topology B) extends SiteEquivalence A B J K where
  forward_preserves : Preserves equivalence.forward M N
  backward_preserves : Preserves equivalence.backward N M

namespace MarkedEquivalence
variable (E : MarkedEquivalence M N J K)

theorem marked_components :
    (∀ a, M.marked (E.equivalence.unit.app a).hom) ∧
    (∀ b, N.marked (E.equivalence.counit.app b).hom) :=
  ⟨fun _ => M.iso _, fun _ => N.iso _⟩

/-- The inverse on hom-sets comes from the unit. Surjectivity on hom-sets
uses counit naturality and the forward triangle. -/
def inverseHom (D : AdjointEquivalence A B)
    {a b} (h : B.Hom (D.forward.obj a) (D.forward.obj b)) : A.Hom a b :=
  A.comp (D.unit.app a).hom (A.comp (D.backward.map h) (D.unit.app b).inv)

theorem recover_arrow (D : AdjointEquivalence A B) {a b} (f : A.Hom a b) :
    inverseHom D (D.forward.map f) = f := by
  have nat : A.comp f (D.unit.app b).hom =
      A.comp (D.unit.app a).hom (D.backward.map (D.forward.map f)) := D.unit.naturality f
  unfold inverseHom
  rw [← A.assoc, ← nat, A.assoc, Iso.hom_inv, A.comp_id]

theorem recover_image (D : AdjointEquivalence A B) {a b}
    (h : B.Hom (D.forward.obj a) (D.forward.obj b)) :
    D.forward.map (inverseHom D h) = h := by
  have inv : D.forward.map (D.unit.app b).inv = (D.counit.app (D.forward.obj b)).hom := by
    have unit : B.comp (D.forward.map (D.unit.app b).inv) (D.forward.map (D.unit.app b).hom) =
        B.id _ := by rw [← D.forward.map_comp, Iso.inv_hom, D.forward.map_id]
    rw [← B.comp_id (D.forward.map (D.unit.app b).inv), ← D.triangle_forward b,
        ← B.assoc, unit, B.id_comp]
  have nat : B.comp (D.forward.map (D.backward.map h)) (D.counit.app (D.forward.obj b)).hom =
      B.comp (D.counit.app (D.forward.obj a)).hom h := D.counit.naturality h
  unfold inverseHom
  rw [D.forward.map_comp, D.forward.map_comp, inv, nat,
    ← B.assoc, D.triangle_forward, B.id_comp]

def homBijection (D : AdjointEquivalence A B) : FullyFaithful D.forward where
  preimage := inverseHom D
  preimage_map := recover_arrow D
  map_preimage := recover_image D

theorem reflects_marks : ExactMarks E.equivalence.forward M N := by
  intro a b f
  refine ⟨E.forward_preserves f, fun hf => ?_⟩
  have g : M.marked (inverseHom E.equivalence (E.equivalence.forward.map f)) :=
    M.transport (E.equivalence.unit.app a) _ (E.equivalence.unit.app b).symm
      (E.backward_preserves _ hf)
  rwa [recover_arrow] at g

end MarkedEquivalence

/-- Object lifts supply essential surjectivity without identifying distinct
isomorphic copies. The hom bijections include preservation of composition
and identities through 'forward'. -/
structure Lift (M : Marking A) (N : Marking B) (J : Topology A) (K : Topology B) where
  forward : Functor A B
  homs : FullyFaithful forward
  representatives : Lifts (Functor.id B) forward
  gauges : ExactMarks forward M N
  covers : ExactTrace forward J K

def MarkedEquivalence.lift (E : MarkedEquivalence M N J K) : Lift M N J K where
  forward := E.equivalence.forward
  homs := MarkedEquivalence.homBijection E.equivalence
  representatives := ⟨E.equivalence.backward.obj, E.equivalence.counit.app⟩
  gauges := E.reflects_marks
  covers := E.forward_trace

namespace Lift
variable (L : Lift M N J K)

private def trivialFull (B : Category) : FullyFaithful (Functor.id B) :=
  ⟨fun f => f, fun _ => rfl, fun _ => rfl⟩

private def identityLift (F : Functor A B) : Lifts F (Functor.id B) where
  obj := F.obj
  comparison _ := ⟨B.id _, B.id _, B.id_comp _, B.id_comp _⟩

def adjoint : AdjointEquivalence A B :=
  compare (identityLift L.forward) L.representatives L.homs (trivialFull B)

theorem forward_map {a b} (f : A.Hom a b) :
    L.adjoint.forward.map f = L.forward.map f := by
  change B.comp (B.id _) (B.comp (L.forward.map f) (B.id _)) = _
  rw [B.id_comp, B.comp_id]

theorem back_marks : Preserves L.adjoint.backward N M := by
  intro a b g hg
  apply (L.gauges _).mpr
  change N.marked (L.forward.map ((L.representatives.functor L.homs).map g))
  rw [L.representatives.map_formula]
  exact N.transport (L.representatives.comparison a) g
    (L.representatives.comparison b).symm hg

theorem exact_trace : ExactTrace L.adjoint.forward J K := by
  intro a S
  refine (L.covers a S).trans (J.congr _ _ ?_)
  intro b f
  change S.mem (L.forward.map f) ↔ S.mem (L.adjoint.forward.map f)
  rw [L.forward_map]
  exact Iff.rfl

def comparison : MarkedEquivalence M N J K where
  equivalence := L.adjoint
  forward_trace := L.exact_trace
  backward_trace := L.adjoint.trace_backward J K L.exact_trace
  forward_preserves := by
    intro a b f hf
    rw [L.forward_map]
    exact (L.gauges f).mp hf
  backward_preserves := L.back_marks

end Lift

theorem equivalence_iff_lift :
    Nonempty (MarkedEquivalence M N J K) ↔ Nonempty (Lift M N J K) :=
  ⟨fun ⟨e⟩ => ⟨e.lift⟩, fun ⟨l⟩ => ⟨l.comparison⟩⟩

/-- A skeletal category has equal objects whenever there is an isomorphism.
Its objects need not be skeletal for mutual reachability. -/
def Skeletal (C : Category) := ∀ {a b}, Iso C a b → a = b

/-- A candidate permutation of the objects with all its arrow data. -/
structure SkeletonLift (M : Marking A) (N : Marking B) (J : Topology A) (K : Topology B) where
  forward : Functor A B
  back : B.Obj → A.Obj
  left : ∀ a, back (forward.obj a) = a
  right : ∀ b, forward.obj (back b) = b
  homs : FullyFaithful forward
  gauges : ExactMarks forward M N
  covers : ExactTrace forward J K

private def isoOfEq {a b : A.Obj} (h : a = b) : Iso A a b := by
  subst b
  exact ⟨A.id _, A.id _, A.id_comp _, A.id_comp _⟩

def SkeletonLift.lift (L : SkeletonLift M N J K) : Lift M N J K where
  forward := L.forward
  homs := L.homs
  representatives := ⟨L.back, fun b => isoOfEq (L.right b)⟩
  gauges := L.gauges
  covers := L.covers

def MarkedEquivalence.skeletonLift (E : MarkedEquivalence M N J K)
    (a : Skeletal A) (b : Skeletal B) : SkeletonLift M N J K where
  forward := E.equivalence.forward
  back := E.equivalence.backward.obj
  left x := (a (E.equivalence.unit.app x)).symm
  right y := b (E.equivalence.counit.app y)
  homs := E.lift.homs
  gauges := E.lift.gauges
  covers := E.lift.covers

/-- A presentation of the reachability order. Each element is represented
by some object, and the order sees exactly non-emptiness of hom-sets. -/
structure ReachOrder (C : Category) (P : Type i) where
  cls : C.Obj → P
  rep : P → C.Obj
  onto : ∀ p, cls (rep p) = p
  le : P → P → Prop
  antisymm : ∀ {p q}, le p q → le q p → p = q
  exact : ∀ a b, le (cls a) (cls b) ↔ Nonempty (C.Hom a b)

variable {P : Type i} {Q : Type j}

theorem ReachOrder.same (R : ReachOrder A P) {a b}
    (f : A.Hom a b) (g : A.Hom b a) : R.cls a = R.cls b :=
  R.antisymm ((R.exact a b).mpr ⟨f⟩) ((R.exact b a).mpr ⟨g⟩)

theorem ReachOrder.sameAtRep (R : ReachOrder A P) (F : Functor A B)
    (S : ReachOrder B Q) (a : A.Obj) :
    S.cls (F.obj (R.rep (R.cls a))) = S.cls (F.obj a) := by
  have t : R.le (R.cls a) (R.cls a) := (R.exact _ _).mpr ⟨A.id a⟩
  obtain ⟨f⟩ := (R.exact (R.rep (R.cls a)) a).mp (by rw [R.onto]; exact t)
  obtain ⟨g⟩ := (R.exact a (R.rep (R.cls a))).mp (by rw [R.onto]; exact t)
  exact S.same (F.map f) (F.map g)

structure ReachIso (R : ReachOrder A P) (S : ReachOrder B Q) where
  send : P → Q
  back : Q → P
  left : ∀ p, back (send p) = p
  right : ∀ q, send (back q) = q
  order : ∀ p q, R.le p q ↔ S.le (send p) (send q)

def MarkedEquivalence.reachIso (E : MarkedEquivalence M N J K)
    (R : ReachOrder A P) (S : ReachOrder B Q) : ReachIso R S where
  send p := S.cls (E.equivalence.forward.obj (R.rep p))
  back q := R.cls (E.equivalence.backward.obj (S.rep q))
  left p := by
    rw [S.sameAtRep]
    exact (R.same (E.equivalence.unit.app _).inv (E.equivalence.unit.app _).hom).trans (R.onto _)
  right q := by
    rw [R.sameAtRep]
    exact (S.same (E.equivalence.counit.app _).hom (E.equivalence.counit.app _).inv).trans (S.onto _)
  order p q := by
    have t := R.exact (R.rep p) (R.rep q)
    rw [R.onto, R.onto] at t
    exact t.trans <| Iff.trans
      ⟨fun ⟨f⟩ => ⟨E.equivalence.forward.map f⟩, fun ⟨g⟩ => ⟨E.lift.homs.preimage g⟩⟩
      (S.exact _ _).symm

/-- A prescribed reachability isomorphism has a marked adjoint equivalence
above it precisely when the object fibres can be paired and the hom bijections
on that pairing respect units, products, markings and covering sieves. -/
theorem lifts_iff_skeleton (a : Skeletal A) (b : Skeletal B)
    {R : ReachOrder A P} {S : ReachOrder B Q} (d : ReachIso R S) :
    (∃ E : MarkedEquivalence M N J K, ∀ x, S.cls (E.equivalence.forward.obj x) = d.send (R.cls x)) ↔
    (∃ F : SkeletonLift M N J K, ∀ x, S.cls (F.forward.obj x) = d.send (R.cls x)) :=
  ⟨fun ⟨e, h⟩ => ⟨e.skeletonLift a b, h⟩, fun ⟨f, h⟩ => ⟨f.lift.comparison, h⟩⟩

theorem marked_site_criterion (a : Skeletal A) (b : Skeletal B)
    (R : ReachOrder A P) (S : ReachOrder B Q) :
    Nonempty (MarkedEquivalence M N J K) ↔
    ∃ (d : ReachIso R S) (F : SkeletonLift M N J K),
      ∀ x, S.cls (F.forward.obj x) = d.send (R.cls x) := by
  constructor
  · rintro ⟨e⟩
    exact ⟨e.reachIso R S, e.skeletonLift a b, fun x =>
      (R.sameAtRep e.equivalence.forward S x).symm⟩
  · rintro ⟨_, f, _⟩
    exact ⟨f.lift.comparison⟩

#print axioms equivalence_iff_lift
#print axioms MarkedEquivalence.reachIso
#print axioms lifts_iff_skeleton
#print axioms marked_site_criterion
end MSFS.MarkedSiteLifting
