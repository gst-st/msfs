import Std

/-!
For the size proposition in the MSFS manuscript, model the product of copies
of C₂ by pointwise XOR. These lemmas give the two ingredients in the atom
count: distinct coordinate quotients, and a finite table for each subgroup
containing a basic open neighbourhood. Topology, category equivalence and the
universe bounds are handled in the manuscript.
-/
namespace MSFS.StrCatActions

abbrev Group (ι : Type u) := ι → Bool

def add (x y : Group ι) : Group ι := fun i => xor (x i) (y i)

def act (i : ι) (x : Group ι) (b : Bool) : Bool := xor (x i) b

theorem act_zero (i : ι) (b : Bool) : act i (fun _ => false) b = b := by
  cases b <;> rfl

theorem act_add (i : ι) (x y : Group ι) (b : Bool) :
    act i (add x y) b = act i x (act i y b) := by
  simp only [act, add]
  cases x i <;> cases y i <;> cases b <;> rfl

theorem coordinate_transitive (i : ι) (a b : Bool) :
    ∃ x : Group ι, act i x a = b := by
  exact ⟨fun _ => xor a b, by cases a <;> cases b <;> rfl⟩

/-- A flip at j fixes the source action and flips every point of the target. -/
theorem no_equivariant_map [DecidableEq ι] {i j : ι} (hne : i ≠ j)
    (f : Bool → Bool) : ¬ ∀ (x : Group ι) (b : Bool), f (act i x b) = act j x (f b) := by
  intro equivariant
  let flipJ : Group ι := fun k => decide (k = j)
  have h := equivariant flipJ false
  simp [act, flipJ, hne] at h

abbrev Coordinates (s : List ι) := { i : ι // i ∈ s }

def restrict (s : List ι) (x : Group ι) : Coordinates s → Bool := fun i => x i.val

def extend [DecidableEq ι] (s : List ι) (v : Coordinates s → Bool) : Group ι :=
  fun i => if h : i ∈ s then v ⟨i, h⟩ else false

theorem extend_restrict [DecidableEq ι] (s : List ι) (v : Coordinates s → Bool) :
    restrict s (extend s v) = v := by
  funext i
  simp [restrict, extend, i.property]

/-- The predicate on the right is an explicit table on the finite coordinate
    quotient. Its inverse image is the original subgroup. -/
theorem subgroup_from_coordinates [DecidableEq ι] (s : List ι) (H : Group ι → Prop)
    (closed : ∀ x y, H x → H y → H (add x y))
    (containsKernel : ∀ x, (∀ i ∈ s, x i = false) → H x) (x : Group ι) :
    H x ↔ H (extend s (restrict s x)) := by
  let y := extend s (restrict s x)
  have same (i : ι) (hi : i ∈ s) : x i = y i := by
    simp [y, extend, restrict, hi]
  have inKernel : H (add x y) := by
    apply containsKernel
    intro i hi
    simp [add, same i hi]
  have xy : add x (add x y) = y := by
    funext i
    simp only [add]
    cases x i <;> cases y i <;> rfl
  have yx : add y (add x y) = x := by
    funext i
    simp only [add]
    cases x i <;> cases y i <;> rfl
  constructor
  · intro hx
    exact (congrArg H xy).mp (closed x (add x y) hx inKernel)
  · intro hy
    exact (congrArg H yx).mp (closed y (add x y) hy inKernel)

end MSFS.StrCatActions
