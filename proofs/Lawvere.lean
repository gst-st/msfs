import Std

/-! Lawvere's pointwise diagonal argument in the ordinary category used in
    lem:lawvere-inf. Arrows compose in source order. The evaluation map below
    is the uncurrying of the weakly point-surjective map A → Y^A. -/
namespace MSFS.Lawvere

structure Category (Obj : Type u) where
  Hom : Obj → Obj → Type v
  id : (X : Obj) → Hom X X
  comp : {X Y Z : Obj} → Hom X Y → Hom Y Z → Hom X Z
  id_comp : ∀ {X Y} (f : Hom X Y), comp (id X) f = f
  comp_id : ∀ {X Y} (f : Hom X Y), comp f (id Y) = f
  assoc : ∀ {X Y Z W} (f : Hom X Y) (g : Hom Y Z) (h : Hom Z W),
    comp (comp f g) h = comp f (comp g h)

structure Square {Obj : Type u} (C : Category Obj) (A : Obj) where
  obj : Obj
  fst : C.Hom obj A
  snd : C.Hom obj A
  pair : {X : Obj} → C.Hom X A → C.Hom X A → C.Hom X obj
  fst_pair : ∀ {X} (x y : C.Hom X A), C.comp (pair x y) fst = x
  snd_pair : ∀ {X} (x y : C.Hom X A), C.comp (pair x y) snd = y
  unique : ∀ {X} (q : C.Hom X obj) (x y : C.Hom X A),
    C.comp q fst = x → C.comp q snd = y → q = pair x y

variable {Obj : Type u} {C : Category Obj} {A T Y : Obj}

/-- With T terminal the testing arrows are precisely the global points.
    The argument actually works for any fixed testing object T. -/
def WeaklyPointSurjective (P : Square C A) (ev : C.Hom P.obj Y) (T : Obj) : Prop :=
  ∀ g : C.Hom A Y, ∃ a : C.Hom T A, ∀ x : C.Hom T A,
    C.comp (P.pair a x) ev = C.comp x g

theorem diagonal_on_point (P : Square C A) (a : C.Hom T A) :
    C.comp a (P.pair (C.id A) (C.id A)) = P.pair a a := by
  apply P.unique
  · rw [C.assoc, P.fst_pair, C.comp_id]
  · rw [C.assoc, P.snd_pair, C.comp_id]

theorem fixed_point (P : Square C A) (ev : C.Hom P.obj Y)
    (surj : WeaklyPointSurjective P ev T) (f : C.Hom Y Y) :
    ∃ y : C.Hom T Y, C.comp y f = y := by
  let diagonal := P.pair (C.id A) (C.id A)
  obtain ⟨a, represents⟩ := surj (C.comp diagonal (C.comp ev f))
  refine ⟨C.comp (P.pair a a) ev, ?_⟩
  calc
    C.comp (C.comp (P.pair a a) ev) f
        = C.comp (P.pair a a) (C.comp ev f) := C.assoc _ _ _
    _ = C.comp (C.comp a diagonal) (C.comp ev f) := by rw [diagonal_on_point]
    _ = C.comp a (C.comp diagonal (C.comp ev f)) := C.assoc _ _ _
    _ = C.comp (P.pair a a) ev := (represents a).symm

end MSFS.Lawvere
