import SiteCoverage

/-! Topologies detected by points from a family of probes. Comparing such
topologies needs only a two-sided retract check, including empty families. -/
namespace MSFS.ProbeCoverage
open BoundedStageSites
universe u v w z i j
variable {A : Category.{u,v}} {B : Category.{w,z}} {I : Type i} {H : Type j}

def probes (P : I → A.Obj) : Topology A where
  covers {x} S := ∀ i, ∀ f : A.Hom (P i) x, S.mem f
  congr _ _ h := ⟨fun t i f => (h f).mp (t i f), fun t i f => (h f).mpr (t i f)⟩
  maximal _ _ _ := trivial
  stable _ f h i g := h i (A.comp g f)
  transitive _ T h ht i f := by
    have e : T.mem (A.comp (A.id (P i)) f) := ht f (h i f) i (A.id (P i))
    rwa [A.id_comp] at e

def via (P : I → A.Obj) (x : A.Obj) : Sieve A x where
  mem {y} f := ∃ i, ∃ a : A.Hom y (P i), ∃ b : A.Hom (P i) x, A.comp a b = f
  down _ g := by
    rintro ⟨i,a,b,rfl⟩
    exact ⟨i, A.comp g a, b, A.assoc ..⟩

theorem covers_via (P : I → A.Obj) (x : A.Obj) : (probes P).covers (via P x) :=
  fun i f => ⟨i, A.id _, f, A.id_comp f⟩

def Retracts (P : I → A.Obj) (Q : H → A.Obj) :=
  ∀ j, ∃ i, ∃ a : A.Hom (Q j) (P i), ∃ b : A.Hom (P i) (Q j), A.comp a b = A.id _

theorem inclusion (P : I → A.Obj) (Q : H → A.Obj) :
    (∀ x, ∀ S : Sieve A x, (probes P).covers S → (probes Q).covers S) ↔ Retracts P Q := by
  constructor
  · intro h j
    exact h _ _ (covers_via P (Q j)) j (A.id _)
  · intro h x S hp j f
    obtain ⟨i,a,b,e⟩ := h j
    have t := S.down _ a (hp i (A.comp b f))
    rwa [← A.assoc,e,A.id_comp] at t

theorem trace_map (F : Functor A B) (ff : FullyFaithful F)
    (P : I → A.Obj) (x : A.Obj) (S : Sieve B (F.obj x)) :
    (probes P).covers (S.trace F) ↔ (probes (fun i => F.obj (P i))).covers S := by
  constructor
  · intro h i g
    have t : S.mem (F.map (ff.preimage g)) := h i (ff.preimage g)
    rwa [ff.map_preimage] at t
  · exact fun h i g => h i (F.map g)

theorem exact_iff (E : AdjointEquivalence A B) (P : I → A.Obj) (Q : H → B.Obj) :
    ExactTrace E.forward (probes P) (probes Q) ↔
      Retracts (fun i => E.forward.obj (P i)) Q ∧ Retracts Q (fun i => E.forward.obj (P i)) := by
  let T i := E.forward.obj (P i)
  have ff := MarkedSiteLifting.MarkedEquivalence.homBijection E
  constructor
  · intro h
    have all (y : B.Obj) (S : Sieve B y) : (probes Q).covers S ↔ (probes T).covers S := by
      let e := E.counit.app y
      exact ((probes Q).iso_pull S e).symm.trans <| (h _ _).trans <|
        (trace_map _ ff P _ _).trans ((probes T).iso_pull S e)
    exact ⟨(inclusion T Q).mp (fun y S => (all y S).mpr),
           (inclusion Q T).mp (fun y S => (all y S).mp)⟩
  · rintro ⟨l,r⟩ x S
    exact Iff.trans ⟨(inclusion Q T).mpr r _ S, (inclusion T Q).mpr l _ S⟩
      (trace_map _ ff P _ _).symm

#print axioms inclusion
#print axioms exact_iff
end MSFS.ProbeCoverage
