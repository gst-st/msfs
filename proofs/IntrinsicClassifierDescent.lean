import Std

/-! Finite represented-object descent on a five-element classifier site.
The generating charts are w, u, v. Over s and t the two maximal charts
are u and v with overlap w. The second site is the four-element diamond. -/
namespace MSFS.IntrinsicClassifierDescent

inductive C | w | u | v | s | t deriving DecidableEq
inductive D | w | u | v | s deriving DecidableEq

def below : C → C → Bool
  | .w, _ | _, .t | .u, .u | .u, .s | .v, .v | .v, .s | .s, .s => true
  | _, _ => false

def clip : C → D
  | .w => .w | .u => .u | .v => .v | .s | .t => .s

def includeChart : D → C
  | .w => .w | .u => .u | .v => .v | .s => .s

def belowD (x y : D) := below (includeChart x) (includeChart y)

theorem clip_section (d : D) : clip (includeChart d) = d := by cases d <;> rfl

theorem below_refl (x : C) : below x x := by cases x <;> decide

theorem below_trans (x y z : C) : below x y → below y z → below x z := by
  cases x <;> cases y <;> cases z <;> decide

theorem below_antisymm (x y : C) : below x y → below y x → x = y := by
  cases x <;> cases y <;> decide

/-- For a downward-closed sieve, containment of all basic charts below x
is equivalent to containing the generating covering family of x. -/
def Covers (x : C) (sieve : C → Prop) : Prop :=
  ∀ b ∈ [C.w, .u, .v], below b x → sieve b

def pull (x : C) (sieve : C → Prop) (z : C) := below z x ∧ sieve z

theorem overlap (z : C) : (below z .u ∧ below z .v) ↔ z = .w := by
  cases z <;> decide

theorem covers_at_tops (x : C) (hx : x = .s ∨ x = .t) (sieve : C → Prop)
    (down : ∀ a b, below a b → sieve b → sieve a) :
    Covers x sieve ↔ sieve .u ∧ sieve .v := by
  have hwu := down .w .u (by decide)
  rcases hx with rfl | rfl <;> simp_all [Covers, below]

theorem maximal_covers (x : C) : Covers x (fun z => below z x) :=
  fun _ _ h => h

theorem covers_stable {x y : C} (hxy : below x y) {sieve : C → Prop}
    (hy : Covers y sieve) : Covers x (pull x sieve) :=
  fun b hb hbx => ⟨hbx, hy b hb (below_trans b x y hbx hxy)⟩

theorem covers_transitive {x : C} {r s : C → Prop} (hr : Covers x r)
    (hs : ∀ z, below z x → r z → Covers z (pull z s)) : Covers x s := by
  intro b hb hbx
  exact (hs b hbx (hr b hb hbx) b hb (below_refl b)).2

theorem empty_never_covers (x : C) : ¬ Covers x (fun _ => False) := by
  intro h
  exact h .w (by decide) (by cases x <;> decide)

/-- The trace topology on D tests exactly the same three charts. -/
def CoversD (x : D) (sieve : D → Prop) : Prop :=
  ∀ b ∈ [D.w, .u, .v], belowD b x → sieve b

theorem trace_covers (x : D) (sieve : C → Prop) :
    Covers (includeChart x) sieve ↔ CoversD x (fun d => sieve (includeChart d)) := by
  constructor
  · intro h b hb hbx
    cases b <;> simp_all [Covers, belowD, includeChart]
  · intro h b hb hbx
    simp only [List.mem_cons, List.not_mem_nil, or_false] at hb
    rcases hb with rfl | rfl | rfl
    · exact h .w (by decide) hbx
    · exact h .u (by decide) hbx
    · exact h .v (by decide) hbx

/-- The sieve over x on which the represented classifier y has a section. -/
def representedSieve (x y z : C) : Prop := below z x ∧ below z y

theorem covered_iff_clip (x y : C) :
    Covers x (representedSieve x y) ↔ belowD (clip x) (clip y) := by
  cases x <;> cases y <;>
    simp [Covers, representedSieve, below, belowD, clip, includeChart]

theorem covered_in_diamond (x y : D) :
    CoversD x (fun z => belowD z x ∧ belowD z y) ↔ belowD x y := by
  have h := (trace_covers x (representedSieve (includeChart x) (includeChart y))).symm.trans
    (covered_iff_clip (includeChart x) (includeChart y))
  simpa only [clip_section, representedSieve, belowD] using h

/-- An actual matching object consists of the independent lower/upper
choices on u and v. Their restrictions to w always agree. -/
def localPair (x : D) : Bool × Bool := (belowD .u x, belowD .v x)

def glue : Bool × Bool → D
  | (false, false) => .w | (true, false) => .u
  | (false, true) => .v | (true, true) => .s

theorem glue_restrictions (d : D) : glue (localPair d) = d := by cases d <;> rfl

theorem restrict_glue (p : Bool × Bool) : localPair (glue p) = p := by
  rcases p with ⟨a,b⟩; cases a <;> cases b <;> rfl

theorem matching_order (a b : D) : belowD a b ↔
    ((localPair a).1 = true → (localPair b).1 = true) ∧
    ((localPair a).2 = true → (localPair b).2 = true) := by
  cases a <;> cases b <;> decide

theorem equal_covered_classes (x y : C) :
    (Covers x (representedSieve x y) ∧ Covers y (representedSieve y x)) ↔
      (x = y ∨ (x = .s ∧ y = .t) ∨ (x = .t ∧ y = .s)) := by
  rw [covered_iff_clip, covered_iff_clip]
  cases x <;> cases y <;> decide

theorem distinct_tops : C.s ≠ C.t := by decide

end MSFS.IntrinsicClassifierDescent
