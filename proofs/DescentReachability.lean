import RestrictedMinima

/-! MSFS prop:restricted-idem-descent. The site-theoretic input is isolated
in chart: a comparison of two sheafified probes has a representative on
at least one chart above the source probe. The chart need not split as a
site arrow; minimality only needs a return arrow in the reachability order. -/
namespace MSFS.DescentReachability
open RestrictedMinima

variable {X : Type u} {B : Type v} {Y : Type w}

/-- The objects considered after descent, with the ordinary arrow-existence
relation. origin is an old object having a section in the new object:
for a represented object it can be the representing object itself. -/
structure Completion (S : Stage X B) (Y : Type w) where
  reach : Y → Y → Prop
  refl : ∀ y, reach y y
  trans : ∀ {x y z}, reach x y → reach y z → reach x z
  image : X → Y
  sends : ∀ {x z}, S.reach x z → reach (image x) (image z)
  origin : Y → X
  sectionAt : ∀ y, reach (image (origin y)) y
  chart : ∀ {b c}, reach (image (S.point b)) (image (S.point c)) →
    ∃ t : X, S.reach t (S.point b) ∧ S.reach t (S.point c)

namespace Completion

variable {S : Stage X B} (A : Completion S Y)

theorem reflect_probe {b c : B}
    (h : A.reach (A.image (S.point b)) (A.image (S.point c))) : b = c := by
  obtain ⟨t, fromChart, locally⟩ := A.chart h
  exact S.distinguish (S.trans (S.reverseAtPoint fromChart) locally)

theorem probe_below (y : Y) : A.reach (A.image (S.point (S.seed (A.origin y)))) y :=
  A.trans (A.sends (S.below (A.origin y))) (A.sectionAt y)

def preserved : Stage Y B where
  reach := A.reach
  refl := A.refl
  trans := A.trans
  point := fun b => A.image (S.point b)
  seed := fun y => S.seed (A.origin y)
  below := A.probe_below
  reverseAtPoint := by
    intro y b hy
    have eq := A.reflect_probe (A.trans (A.probe_below y) hy)
    exact eq ▸ A.probe_below y
  distinguish := A.reflect_probe

theorem minimal_labels (y : Y) :
    Minimal A.preserved y ↔ ∃ b, Mutual A.preserved y (A.image (S.point b)) :=
  minimal_iff y

theorem preserved_obstruction {X' : Type u'} {B' : Type v'} {Y' : Type w'}
    {T : Stage X' B'} (D : Completion T Y')
    (size : ∀ f : B' → B, ¬ (∀ a b, f a = f b → a = b)) :
    ¬ Nonempty (Comparison A.preserved D.preserved) :=
  no_comparison_of_no_injection size

#print axioms reflect_probe
#print axioms preserved_obstruction

end Completion

end MSFS.DescentReachability
