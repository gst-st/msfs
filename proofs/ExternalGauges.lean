import UniversalCounit
import SiteCoverage

/-! Exact ordinary external-gauge test with the site and colimit conditions.
The arrow classes may contain arrows with no internal inverse. -/
namespace MSFS.ExternalGauges
open BoundedStageSites SiteColimits SiteCoverage UniversalCounit

universe u v w z i j
variable {A : Category.{u,v}} {B : Category.{w,z}} {L : Functor A B}

abbrev ArrowClass (C : Category) := {a b : C.Obj} → C.Hom a b → Prop

def PreservesArrows (F : Functor A B) (W : ArrowClass A) (V : ArrowClass B) :=
  ∀ {a b} (f : A.Hom a b), W f → V (F.map f)

def PreservesSelected (F : Functor A B) (indices : Category.{i,j} → Prop) :=
  ∀ (I : Category.{i,j}), indices I → ∀ (D : Functor I A) (s : Cocone D),
    IsColimit s → IsColimit (s.map F)

/-- When starting from an existing adjunction the reconstruction recovers
its right action on every arrow and its unit at every object. -/
theorem recover_action (E : Adjunction L) {x y} (g : B.Hom x y) :
    E.universal.right.map g = E.right.map g := by
  change E.universal.transpose (B.comp (E.counit x) g) = _
  rw [← E.natural_counit g]
  exact E.universal.unique _

theorem recover_unit (E : Adjunction L) (x : A.Obj) : E.universal.eta x = E.unit x := by
  change A.comp (E.unit x) (E.right.map (B.id (L.obj x))) = _
  rw [E.right.map_id, A.comp_id]

theorem recover_right (E : Adjunction L) : E.universal.right = E.right := by
  have action : @E.universal.right.map = @E.right.map := by
    funext x y g
    exact recover_action E g
  have ext {f g : Functor B A} (obj : f.obj = g.obj) (maps : HEq (@f.map) (@g.map)) : f = g := by
    cases f
    cases g
    cases obj
    cases maps
    rfl
  exact ext rfl (heq_of_eq action)

variable (W : ArrowClass A) (V : ArrowClass B) (J : Topology A) (K : Topology B)
    (indices : Category.{i,j} → Prop)

def PreservesBoth (L : Functor A B) (R : Functor B A) :=
  PreservesArrows L W V ∧ PreservesArrows R V W ∧
  PreservesCovers L J K ∧ PreservesCovers R K J ∧ PreservesSelected R indices

def Idem4 (L : Functor A B) :=
  ∃ E : Adjunction L, (∀ a, W (E.unit a)) ∧ (∀ b, V (E.counit b)) ∧
    PreservesBoth W V J K indices L E.right ∧ PreservesSelected L indices

def UniversalTest (L : Functor A B) :=
  ∃ U : Universal L, (∀ a, W (U.eta a)) ∧ (∀ b, V (U.eps b)) ∧
    PreservesBoth W V J K indices L U.right

theorem external_criterion :
    Idem4 W V J K indices L ↔ UniversalTest W V J K indices L := by
  constructor
  · rintro ⟨E, unit, counit, tests, _⟩
    refine ⟨E.universal, fun a => ?_, counit, ?_⟩
    · rw [recover_unit]
      exact unit a
    · rw [recover_right]
      exact tests
  · rintro ⟨U, unit, counit, tests⟩
    exact ⟨U.adjunction, unit, counit, tests, fun _ _ _ => U.preserves_colimits⟩

#print axioms recover_action
#print axioms recover_unit
#print axioms external_criterion
end MSFS.ExternalGauges
