import RestrictedMinima

/-! A reachability class can contain several inequivalent objects. Here
`c` and `d` code object-equivalence classes. Only realized codes inside
the chosen mutual-reachability class are counted. The extra hypotheses
on the comparison follow from preservation of object equivalences and
the invertible unit and counit, not from arrow existence alone. -/
namespace MSFS.RestrictedMinima

variable {X : Type u} {Y : Type v} {B : Type w} {D : Type z}
variable {A : Type r} {C : Type s} {I : Type t}
variable {S : Stage X B} {T : Stage Y D} {c : X → A} {d : Y → C}

def Fibre (S : Stage X B) (c : X → A) (x : X) :=
  {a : A // ∃ y, Mutual S x y ∧ c y = a}

structure ClassComparison (S : Stage X B) (T : Stage Y D) (c : X → A) (d : Y → C)
    extends Comparison S T where
  send_congr : ∀ {x y}, c x = c y → d (send x) = d (send y)
  back_congr : ∀ {x y}, d x = d y → c (back x) = c (back y)
  unit_class : ∀ x, c (back (send x)) = c x
  counit_class : ∀ y, d (send (back y)) = d y

namespace ClassComparison

variable (E : ClassComparison S T c d)

def symm : ClassComparison T S d c where
  toComparison := E.toComparison.symm
  send_congr := E.back_congr
  back_congr := E.send_congr
  unit_class := E.counit_class
  counit_class := E.unit_class

/-- Transport the profile at *any* reachability class, including classes
that do not contain a point. No globally chosen representatives are needed. -/
theorem fibre_bijection {x : X} {y : Y} (h : Mutual T (E.send x) y) :
    ∃ f : Fibre S c x → Fibre T d y, ∃ g : Fibre T d y → Fibre S c x,
      (∀ a, g (f a) = a) ∧ (∀ b, f (g b) = b) := by
  let relation := fun a : Fibre S c x => fun b : Fibre T d y =>
    ∃ z, c z = a.val ∧ d (E.send z) = b.val
  have left : ∀ a, ∃ b, relation a b := by
    intro a
    obtain ⟨z, hz, eq⟩ := a.property
    have r : Mutual T y (E.send z) :=
      ⟨T.trans h.2 (E.sends hz.1), T.trans (E.sends hz.2) h.1⟩
    exact ⟨⟨d (E.send z), E.send z, r, rfl⟩, z, eq, rfl⟩
  have right : ∀ b, ∃ a, relation a b := by
    intro b
    obtain ⟨z, hz, eq⟩ := b.property
    have r : Mutual S x (E.back z) :=
      ⟨S.trans (E.unit x).1 (E.backs (T.trans h.1 hz.1)),
       S.trans (E.backs (T.trans hz.2 h.2)) (E.unit x).2⟩
    exact ⟨⟨c (E.back z), E.back z, r, rfl⟩, E.back z, rfl,
      (E.counit_class z).trans eq⟩
  let f := fun a => Classical.choose (left a)
  let g := fun b => Classical.choose (right b)
  refine ⟨f, g, ?_, ?_⟩
  · intro a
    obtain ⟨z, hz, ez⟩ := Classical.choose_spec (right (f a))
    obtain ⟨w, hw, ew⟩ := Classical.choose_spec (left a)
    have eq := E.back_congr (ez.trans ew.symm)
    rw [E.unit_class, E.unit_class] at eq
    exact Subtype.ext (hz.symm.trans (eq.trans hw))
  · intro b
    obtain ⟨z, hz, ez⟩ := Classical.choose_spec (left (g b))
    obtain ⟨w, hw, ew⟩ := Classical.choose_spec (right b)
    exact Subtype.ext (ez.symm.trans ((E.send_congr (hz.trans hw.symm)).trans ew))

/-- The rebuilt stage may have the same minimal labels, yet too many
object classes over *each* label to admit the comparison. -/
theorem small_minimum_obstruction (b : B)
    (small : ∀ f : I → Fibre S c (S.point b), ¬ (∀ i j, f i = f j → i = j))
    (large : ∀ l : D, ∃ p : I → Y, (∀ i, Mutual T (T.point l) (p i)) ∧
        ∀ i j, d (p i) = d (p j) → i = j) :
    ¬ Nonempty (ClassComparison S T c d) := by
  rintro ⟨E⟩
  obtain ⟨p, hp, distinct⟩ := large (E.toComparison.onLabels b)
  -- Transport this particular indexed family directly. No representative
  -- selection is needed, even for an infinite index set.
  have r (i : I) : Mutual S (S.point b) (E.back (p i)) := by
    have h := E.toComparison.represents b
    exact ⟨S.trans (E.unit _).1 (E.backs (T.trans h.1 (hp i).1)),
      S.trans (E.backs (T.trans (hp i).2 h.2)) (E.unit _).2⟩
  apply small (fun i => ⟨c (E.back (p i)), E.back (p i), r i, rfl⟩)
  intro i j h
  have eq := E.send_congr (x := E.back (p i)) (y := E.back (p j)) (congrArg Subtype.val h)
  exact distinct i j ((E.counit_class _).symm.trans (eq.trans (E.counit_class _)))

end ClassComparison
end MSFS.RestrictedMinima

namespace MSFS.RestrictedMinima

/-- Two isolated reachability classes, each containing three objects.
The codes below yield profiles (1,3) and (2,2), both totalling four.
This is a test of the invariant on coded stages, not an assertion that
either stage is itself a full classifier construction. -/
private def twoBlocks : Stage (Bool × Option Bool) Bool where
  reach := fun x y => x.1 = y.1
  refl := fun _ => rfl
  trans := Eq.trans
  point := fun b => (b, none)
  seed := Prod.fst
  below := fun _ => rfl
  reverseAtPoint := Eq.symm
  distinguish := fun h => h

private def uneven (x : Bool × Option Bool) := (x.1, if x.1 then x.2 else none)
private def evenBlocks (x : Bool × Option Bool) := (x.1, x.2.getD false)

theorem identical_order_profile_obstruction :
    ¬ Nonempty (ClassComparison twoBlocks twoBlocks uneven evenBlocks) := by
  apply ClassComparison.small_minimum_obstruction (I := Bool) false
  · intro f inj
    have single (i : Bool) : (f i).val = (false, none) := by
      obtain ⟨⟨b, o⟩, h, eq⟩ := (f i).property
      have hb : false = b := h.1
      subst b
      exact eq.symm
    have h := inj false true (Subtype.ext ((single false).trans (single true).symm))
    cases h
  · intro b
    exact ⟨fun i => (b, some i), fun _ => ⟨rfl, rfl⟩, fun _ _ h => congrArg Prod.snd h⟩

#print axioms ClassComparison.fibre_bijection
#print axioms ClassComparison.small_minimum_obstruction
#print axioms identical_order_profile_obstruction
end MSFS.RestrictedMinima
