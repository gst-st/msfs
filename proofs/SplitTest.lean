import SiteColimits

/-! The walking idempotent is filtered. Its colimit exists precisely
when the selected idempotent splits. This checks the ordinary diagram
in IdemNot2, independently of any finite rank or Ore surrogate. -/
namespace MSFS.SplitTest
open BoundedStageSites SiteColimits

abbrev walking : Category where
  Obj := Unit
  Hom _ _ := Bool
  id _ := true
  comp f g := f && g
  id_comp f := by cases f <;> rfl
  comp_id f := by cases f <;> rfl
  assoc f g h := by cases f <;> cases g <;> cases h <;> rfl

theorem filtered :
    Nonempty walking.Obj ∧
    (∀ a b, ∃ c, Nonempty (walking.Hom a c) ∧ Nonempty (walking.Hom b c)) ∧
    ∀ a b (f g : walking.Hom a b), ∃ (c : walking.Obj) (h : walking.Hom b c),
      walking.comp f h = walking.comp g h :=
  ⟨⟨()⟩, fun _ _ => ⟨(), ⟨true⟩, ⟨true⟩⟩, fun _ _ f g =>
    ⟨(), false, by cases f <;> cases g <;> rfl⟩⟩

variable {A : Category} {x : A.Obj} {e : A.Hom x x}

abbrev diagram (h : A.comp e e = e) : Functor walking A where
  obj _ := x
  map f := if f then A.id x else e
  map_id _ := rfl
  map_comp f g := by
    cases f <;> cases g
    · exact h.symm
    · exact (A.comp_id e).symm
    · exact (A.id_comp e).symm
    · exact (A.id_comp _).symm

def Splits (e : A.Hom x x) : Prop :=
  ∃ (y : A.Obj) (p : A.Hom x y) (i : A.Hom y x), A.comp p i = e ∧ A.comp i p = A.id y

theorem iff_splits (h : A.comp e e = e) :
    (∃ s : Cocone (diagram h), IsColimit s) ↔ Splits e := by
  constructor
  · rintro ⟨s, universal⟩
    let t : Cocone (diagram h) :=
      ⟨x, fun _ => e, fun f => by cases f; exact h; exact A.id_comp e⟩
    obtain ⟨i, hi, _⟩ := universal t
    have eq : A.comp (s.leg ()) i = e := hi ()
    refine ⟨s.vertex, s.leg (), i, eq, ?_⟩
    obtain ⟨u, _, unique⟩ := universal s
    refine (unique _ ?_).trans (unique _ (fun _ => A.comp_id _)).symm
    rintro ⟨⟩
    rw [← A.assoc, eq]
    exact s.commutes (i := ()) (j := ()) false
  · rintro ⟨y, p, i, pi, ip⟩
    have ep : A.comp e p = p := by rw [← pi, A.assoc, ip, A.comp_id]
    refine ⟨⟨y, fun _ => p, fun f => by cases f; exact ep; exact A.id_comp p⟩, ?_⟩
    intro t
    refine ⟨A.comp i (t.leg ()), ?_, ?_⟩
    · rintro ⟨⟩
      change A.comp p _ = _
      rw [← A.assoc, pi]
      exact t.commutes (i := ()) (j := ()) false
    · intro g hg
      have eq : A.comp p g = t.leg () := hg ()
      change g = A.comp i _
      rw [← eq, ← A.assoc, ip, A.id_comp]

theorem missing :
    ¬ ∃ s : Cocone (diagram (A := walking) (x := ()) (e := false) rfl), IsColimit s := by
  intro h
  obtain ⟨_, p, i, pi, ip⟩ := (iff_splits _).mp h
  cases p <;> cases i <;> contradiction

#print axioms filtered
#print axioms iff_splits
#print axioms missing
end MSFS.SplitTest
