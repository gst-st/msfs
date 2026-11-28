import RebuiltPowersetDescent

/-! The exact criterion in ordinary set-valued descent, expressed using
only raw sections, raw restrictions and covering sieves. The supplied
sheafification uses its local unit criterion and the standard inversion
of locally bijective maps; the relation criterion is proved from these. -/
namespace MSFS.RawDescentRelation
open BoundedStageSites RebuiltPowersetDescent

universe u v w
variable {C : Category.{u,v}} {J : Topology C} {F G : Sections.{u,v,w} C}

/-- A predicate on arrows into X holds throughout some covering sieve.
Witnesses inside the predicate may vary from one chart to the next. -/
def Locally (J : Topology C) {X : C.Obj} (p : ∀ {T}, C.Hom T X → Prop) : Prop :=
  ∃ S : Sieve C X, J.covers S ∧ ∀ {T} (f : C.Hom T X), S.mem f → p f

theorem Locally.mono {X : C.Obj} {p q : ∀ {T}, C.Hom T X → Prop} (hp : Locally J p)
    (h : ∀ {T} (f : C.Hom T X), p f → q f) : Locally J q := by
  obtain ⟨S, cover, hs⟩ := hp
  exact ⟨S, cover, fun f hf => h f (hs f hf)⟩

def LocallySurjective (J : Topology C) (p : SectionMap F G) : Prop :=
  ∀ X (y : G.Obj X), Locally J (fun {T} f => ∃ x : F.Obj T, p.app T x = G.res f y)

def LocallyInjective (J : Topology C) (p : SectionMap F G) : Prop :=
  ∀ X (x y : F.Obj X), p.app X x = p.app X y →
    Locally J (fun f => F.res f x = F.res f y)

/-- Standard sheafification interface. The inversion law specifies an inverse
for the actual induced map. The exact relation to be tested is not an input. -/
structure Sheafification (J : Topology C) where
  complete : Sections.{u,v,w} C → Sections.{u,v,w} C
  unit : (F : Sections C) → SectionMap F (complete F)
  maps : {F G : Sections C} → SectionMap F G → SectionMap (complete F) (complete G)
  unit_natural : ∀ {F G : Sections C} (p : SectionMap F G) X x,
    (maps p).app X ((unit F).app X x) = (unit G).app X (p.app X x)
  unit_surj : ∀ F, LocallySurjective J (unit F)
  unit_inj : ∀ F, LocallyInjective J (unit F)
  inverse : ∀ {F G : Sections C} (p : SectionMap F G), LocallySurjective J p →
    LocallyInjective J p → ∃ q : SectionMap (complete G) (complete F),
      (∀ X x, q.app X ((maps p).app X x) = x) ∧ (∀ X y, (maps p).app X (q.app X y) = y)

/-- A subpresheaf of the product, with an explicit restriction law. -/
structure Relation (F G : Sections.{u,v,w} C) where
  holds : (X : C.Obj) → F.Obj X → G.Obj X → Prop
  restrict : ∀ {X T} (f : C.Hom T X) {x y}, holds X x y → holds T (F.res f x) (G.res f y)

def Relation.pairs (r : Relation F G) : Sections C where
  Obj X := { z : F.Obj X × G.Obj X // r.holds X z.1 z.2 }
  res f z := ⟨(F.res f z.val.1, G.res f z.val.2), r.restrict f z.property⟩
  res_id X z := Subtype.ext (Prod.ext (F.res_id X z.val.1) (G.res_id X z.val.2))
  res_comp k f z := Subtype.ext (Prod.ext (F.res_comp k f z.val.1)
    (G.res_comp k f z.val.2))

def Relation.fst (r : Relation F G) : SectionMap r.pairs F :=
  ⟨fun _ z => z.val.1, fun _ _ => rfl⟩
def Relation.snd (r : Relation F G) : SectionMap r.pairs G :=
  ⟨fun _ z => z.val.2, fun _ _ => rfl⟩

/-- Totality and uniqueness are local in both directions. Single-valuedness
starts with two matches on the same object, then refines until they are equal. -/
structure IsMatching (J : Topology C) (r : Relation F G) : Prop where
  totalLeft : ∀ X (x : F.Obj X), Locally J (fun {T} f => ∃ y, r.holds T (F.res f x) y)
  totalRight : ∀ X (y : G.Obj X), Locally J (fun {T} f => ∃ x, r.holds T x (G.res f y))
  uniqueRight : ∀ X (x : F.Obj X) y z, r.holds X x y → r.holds X x z →
    Locally J (fun f => G.res f y = G.res f z)
  uniqueLeft : ∀ X (y : G.Obj X) x z, r.holds X x y → r.holds X z y →
    Locally J (fun f => F.res f x = F.res f z)

theorem projections_local {r : Relation F G} (m : IsMatching J r) :
    (LocallySurjective J r.fst ∧ LocallyInjective J r.fst) ∧
    (LocallySurjective J r.snd ∧ LocallyInjective J r.snd) := by
  refine ⟨⟨?_, ?_⟩, ⟨?_, ?_⟩⟩
  · intro X x
    apply (m.totalLeft X x).mono
    rintro T f ⟨y, hy⟩
    exact ⟨⟨(F.res f x, y), hy⟩, rfl⟩
  · intro X x z h
    change x.val.1 = z.val.1 at h
    have hz : r.holds X x.val.1 z.val.2 := h ▸ z.property
    apply (m.uniqueRight X _ _ _ x.property hz).mono
    intro T k hk
    exact Subtype.ext (Prod.ext (congrArg (F.res k) h) hk)
  · intro X y
    apply (m.totalRight X y).mono
    rintro T f ⟨x, hx⟩
    exact ⟨⟨(x, G.res f y), hx⟩, rfl⟩
  · intro X x z h
    change x.val.2 = z.val.2 at h
    have hz : r.holds X z.val.1 x.val.2 := h ▸ z.property
    apply (m.uniqueLeft X _ _ _ x.property hz).mono
    intro T k hk
    exact Subtype.ext (Prod.ext hk (congrArg (G.res k) h))

variable (A : Sheafification.{u,v,w} J)

def inverseGraph (e : SectionIso (A.complete F) (A.complete G)) : Relation F G where
  holds X x y := e.hom.app X ((A.unit F).app X x) = (A.unit G).app X y
  restrict := by
    intro X T k x y h
    rw [← (A.unit F).natural, ← e.hom.natural, h, (A.unit G).natural]

theorem graph_matching (e : SectionIso (A.complete F) (A.complete G)) :
    IsMatching J (inverseGraph A e) := by
  constructor
  · intro X x
    apply (A.unit_surj G X (e.hom.app X ((A.unit F).app X x))).mono
    rintro T f ⟨y, hy⟩
    refine ⟨y, ?_⟩
    change e.hom.app T ((A.unit F).app T (F.res f x)) = (A.unit G).app T y
    rw [← (A.unit F).natural, ← e.hom.natural, hy]
  · intro X y
    apply (A.unit_surj F X (e.inv.app X ((A.unit G).app X y))).mono
    rintro T f ⟨x, hx⟩
    refine ⟨x, ?_⟩
    change e.hom.app T ((A.unit F).app T x) = (A.unit G).app T (G.res f y)
    rw [hx, e.inv.natural, e.right, (A.unit G).natural]
  · intro X x y z hy hz
    exact A.unit_inj G X y z (hy.symm.trans hz)
  · intro X y x z hx hz
    apply A.unit_inj F X x z
    exact (e.left X _).symm.trans ((congrArg (e.inv.app X) (hx.trans hz.symm)).trans (e.left X _))

private def compose {H : Sections C} (p : SectionMap F G) (q : SectionMap G H) : SectionMap F H where
  app X x := q.app X (p.app X x)
  natural k x := (q.natural k _).trans (congrArg (q.app _) (p.natural k x))

theorem iso_from_relation {r : Relation F G} (m : IsMatching J r) :
    Nonempty (SectionIso (A.complete F) (A.complete G)) := by
  obtain ⟨hl, hr⟩ := projections_local m
  obtain ⟨l, ll, lr⟩ := A.inverse r.fst hl.1 hl.2
  obtain ⟨s, sl, sr⟩ := A.inverse r.snd hr.1 hr.2
  refine ⟨⟨compose l (A.maps r.snd), compose s (A.maps r.fst), ?_, ?_⟩⟩
  · intro X x
    dsimp only [compose]
    rw [sl, lr]
  · intro X y
    dsimp only [compose]
    rw [ll, sr]

theorem completed_iso_iff_raw_relation :
    Nonempty (SectionIso (A.complete F) (A.complete G)) ↔
      ∃ r : Relation F G, IsMatching J r :=
  ⟨fun ⟨e⟩ => ⟨inverseGraph A e, graph_matching A e⟩,
   fun ⟨_, m⟩ => iso_from_relation A m⟩

/-- On a rigid test object even a single local witness at the identity
is already an actual section. -/
theorem locally_at_identity {P : C.Obj}
    (rigid : ∀ S : Sieve C P, J.covers S → S.mem (C.id P))
    {p : ∀ {T}, C.Hom T P → Prop} (h : Locally J p) : p (C.id P) := by
  obtain ⟨S, cover, allSections⟩ := h
  exact allSections _ (rigid S cover)

/-- Thus the unit changes no section at a rigid probe. The second part is
surjectivity onto every completed section, not just onto old representatives. -/
theorem unit_bijective_at_rigid (P : C.Obj)
    (rigid : ∀ S : Sieve C P, J.covers S → S.mem (C.id P)) (F : Sections C) :
    Function.Injective ((A.unit F).app P) ∧
    (∀ y, ∃ x, (A.unit F).app P x = y) := by
  constructor
  · intro x y h
    have hx := locally_at_identity rigid (A.unit_inj F P x y h)
    exact (F.res_id P x).symm.trans (hx.trans (F.res_id P y))
  · intro y
    obtain ⟨x, hx⟩ := locally_at_identity rigid (A.unit_surj F P y)
    exact ⟨x, hx.trans ((A.complete F).res_id P y)⟩

/-- Raw sections of a represented classifier are actual arrows into it.
The exact raw criterion therefore specializes to any indexed family of
classifier objects on an ordinary site, including the powerset family. -/
def represented (C : Category.{u,v}) (K : C.Obj) : Sections.{u,v,v} C where
  Obj T := C.Hom T K
  res f s := C.comp f s
  res_id _ s := C.id_comp s
  res_comp f g s := C.assoc f g s

theorem represented_iso_iff_raw_relation (A : Sheafification.{u,v,v} J) (K L : C.Obj) :
    Nonempty (SectionIso (A.complete (represented C K)) (A.complete (represented C L))) ↔
      ∃ r : Relation (represented C K) (represented C L), IsMatching J r :=
  completed_iso_iff_raw_relation A

#print axioms unit_bijective_at_rigid
/-- info: 'MSFS.RawDescentRelation.represented_iso_iff_raw_relation' does not depend on any axioms -/
#guard_msgs in
#print axioms represented_iso_iff_raw_relation
#print axioms projections_local
#print axioms graph_matching
#print axioms iso_from_relation
#print axioms completed_iso_iff_raw_relation
end MSFS.RawDescentRelation
