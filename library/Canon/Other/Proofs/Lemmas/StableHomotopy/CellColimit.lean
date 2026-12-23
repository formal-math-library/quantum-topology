import Canon.Other.Proofs.Lemmas.StableHomotopy.CellWedge
import Canon.Other.Proofs.Lemmas.StableHomotopy.Cofibre
import Mathlib.Topology.Separation.Basic

/-!
# Closed points and closed inclusions in cell attachments

The wedges of spheres have closed points. The inclusion of the target in the cone of a map out of
a spectrum with closed points is a closed embedding in every level, and the points outside it are
closed, whatever the target is. So sequences of such cones meet the hypotheses under which stable
homotopy commutes with the colimit.

## Main results

* `Canon.StableHomotopy.CellWedge.t1Space_space`: points of wedges of spheres are closed.
* `Canon.StableHomotopy.Spectrum.isClosedEmbedding_coneTarget`: the closed embedding.
* `Canon.StableHomotopy.Spectrum.isClosed_singleton_of_notMem_coneTarget`: the new closed points.
-/

noncomputable section

namespace Canon

namespace StableHomotopy

open scoped unitInterval Topology
open CategoryTheory Topology Set

namespace CellWedge

variable {R : Type} {level dim : R → ℕ} {n : ℕ}

theorem isClosed_boundary (m : ℕ) : IsClosed (Cube.boundary (Fin m)) := by
  have : Cube.boundary (Fin m) = ⋃ i, (fun y : Fin m → I => y i) ⁻¹' {0, 1} := by
    ext y
    simp [Cube.boundary]
  rw [this]
  exact isClosed_iUnion_of_finite fun i =>
    (toFinite _).isClosed.preimage (continuous_apply i)

/-- The points of a wedge of spheres are closed. -/
instance t1Space_space : T1Space (Space level dim n) := by
  classical
  refine ⟨fun x => isQuotientMap_quot_mk.isClosed_preimage.1 (isClosed_sum_iff.2 ⟨?_, ?_⟩)⟩
  · cases hx : openCube n x with
    | some a =>
      refine (Set.Subsingleton.finite fun b hb c hc => ?_).isClosed
      have key : ∀ b : Cube level dim n,
          (Quot.mk _ (.inl b) : Space level dim n) = x → b = a := fun b e => by
        by_cases hb : b.2 ∈ Cube.boundary _
        · exact absurd ((congrArg (openCube n) e).trans hx) (by simp [openCube, hb])
        · exact Option.some_injective _
            ((openCube_mk_of_notMem hb).symm.trans ((congrArg (openCube n) e).trans hx))
      exact (key b hb).trans (key c hc).symm
    | none =>
      have hbase : x = base level dim n := by
        induction x using CellWedge.induction with
        | hb => rfl
        | hmk r j h p =>
          by_cases hp : p ∈ Cube.boundary _
          · exact mk_eq_base r j h hp
          · exact absurd ((openCube_mk_of_notMem (z := ⟨⟨(r, j), h⟩, p⟩) hp).symm.trans hx)
              (Option.some_ne_none _)
      subst hbase
      refine isClosed_sigma_iff.2 fun c => ?_
      convert isClosed_boundary (dim c.1.1 + c.1.2) using 1
      ext p
      refine ⟨fun h => not_not.1 fun hp => ?_, fun h => mk_eq_base c.1.1 c.1.2 c.2 h⟩
      exact Option.some_ne_none _ ((openCube_mk_of_notMem (z := ⟨c, p⟩) hp).symm.trans
        ((congrArg (openCube n) h).trans openCube_base))
  · exact (Set.toFinite _).isClosed

end CellWedge

instance t1Space_cellWedge {R : Type} (level dim : R → ℕ) (q : ℕ) :
    T1Space ((cellWedge level dim).space q) :=
  CellWedge.t1Space_space

namespace Spectrum

variable {E F : Spectrum} {φ : E ⟶ F} {n : ℕ}

open Classical in
/-- A point of the two pieces of the cone moved into the target where it is glued to it. -/
def coneReduce (φ : E ⟶ F) (n : ℕ) :
    (I × E.space n) ⊕ F.space n → (I × E.space n) ⊕ F.space n
  | .inl (s, x) => if s = 0 then .inr (φ.app n x) else
      if s = 1 ∨ x = E.base n then .inr (F.base n) else .inl (s, x)
  | .inr y => .inr y

theorem coneReduce_eq_of_rel {a b : (I × E.space n) ⊕ F.space n} (h : CofibreRel φ n a b) :
    coneReduce φ n a = coneReduce φ n b := by
  rcases h with x | x | s
  · simp [coneReduce]
  · simp [coneReduce]
  · simp only [coneReduce]
    split_ifs with h₀ h₁
    · rw [φ.map_base]
    · rfl
    · exact absurd (Or.inr trivial) h₁

/-- Points of the two pieces have one image exactly when they are moved to one point. -/
theorem quot_mk_eq_iff {a b : (I × E.space n) ⊕ F.space n} :
    Quot.mk (CofibreRel φ n) a = Quot.mk _ b ↔ coneReduce φ n a = coneReduce φ n b := by
  refine ⟨fun h => congrArg (Quot.lift (coneReduce φ n) fun _ _ => coneReduce_eq_of_rel) h,
    fun h => ?_⟩
  have key : ∀ c, Quot.mk (CofibreRel φ n) c = Quot.mk _ (coneReduce φ n c) := by
    rintro (⟨s, x⟩ | y)
    · simp only [coneReduce]
      split_ifs with h₀ h₁
      · exact h₀ ▸ Quot.sound (.bottom x)
      · rcases h₁ with rfl | rfl
        · exact Quot.sound (.top x)
        · exact Quot.sound (.segment s)
      · rfl
    · rfl
  rw [key a, key b, h]

/-- The inclusion of the target in the cone is a closed embedding when the source has closed
points. -/
theorem isClosedEmbedding_coneTarget (φ : E ⟶ F) (n : ℕ) [T1Space (E.space n)] :
    IsClosedEmbedding (coneTarget φ n) := by
  refine IsClosedEmbedding.of_continuous_injective_isClosedMap (map_continuous _)
    (fun y y' h => Sum.inr_injective (quot_mk_eq_iff.1 h : coneReduce φ n (.inr y) = _))
    fun C hC => isQuotientMap_quot_mk.isClosed_preimage.1 (isClosed_sum_iff.2 ⟨?_, ?_⟩)
  · have h : Sum.inl ⁻¹' (Quot.mk (CofibreRel φ n) ⁻¹' (coneTarget φ n '' C)) =
        {p : I × E.space n | (p.1 = 0 ∧ φ.app n p.2 ∈ C) ∨
          (F.base n ∈ C ∧ (p.1 = 1 ∨ p.2 = E.base n))} := by
      ext ⟨s, x⟩
      constructor
      · rintro ⟨y, hy, e⟩
        have e' : coneReduce φ n (.inr y) = coneReduce φ n (.inl (s, x)) := quot_mk_eq_iff.1 e
        simp only [coneReduce] at e'
        split_ifs at e' with h₀ h₁
        · exact Or.inl ⟨h₀, Sum.inr_injective e' ▸ hy⟩
        · exact Or.inr ⟨Sum.inr_injective e' ▸ hy, h₁⟩
      · rintro (⟨h₀, hx⟩ | ⟨hb, h₁ | h₁⟩)
        · obtain rfl : s = 0 := h₀
          exact ⟨_, hx, (Quot.sound (.bottom x)).symm⟩
        · obtain rfl : s = 1 := h₁
          exact ⟨_, hb, (Quot.sound (.top x)).symm⟩
        · obtain rfl : x = E.base n := h₁
          exact ⟨_, hb, (Quot.sound (.segment s)).symm⟩
    rw [h]
    refine IsClosed.union ((isClosed_singleton.preimage continuous_fst).inter
      (hC.preimage ((map_continuous (φ.app n)).comp continuous_snd))) ?_
    exact isClosed_const.inter ((isClosed_singleton.preimage continuous_fst).union
      (isClosed_singleton.preimage continuous_snd))
  · convert hC using 1
    ext y
    exact ⟨fun ⟨z, hz, e⟩ => Sum.inr_injective (quot_mk_eq_iff.1 e :
      coneReduce φ n (.inr z) = _) ▸ hz, fun hy => ⟨y, hy, rfl⟩⟩

/-- The points of the cone outside the target are closed when the source has closed points. -/
theorem isClosed_singleton_of_notMem_coneTarget [T1Space (E.space n)] {c : CofibreSpace φ n}
    (hc : c ∉ range (coneTarget φ n)) : IsClosed {c} := by
  induction c using cofibre_induction with
  | target y => exact absurd ⟨y, rfl⟩ hc
  | cone s x =>
    have hr : coneReduce φ n (.inl (s, x)) = .inl (s, x) := by
      simp only [coneReduce]
      split_ifs with h₀ h₁
      · subst h₀
        exact absurd ⟨_, (coneMap_zero φ x).symm⟩ hc
      · rcases h₁ with rfl | rfl
        · exact absurd ⟨_, (coneMap_one φ x).symm⟩ hc
        · exact absurd ⟨_, (coneMap_base φ s).symm⟩ hc
      · rfl
    refine isQuotientMap_quot_mk.isClosed_preimage.1 ?_
    convert isClosedMap_inl _ (isClosed_singleton (x := (s, x))) using 1
    ext a
    rw [image_singleton, mem_preimage, mem_singleton_iff, mem_singleton_iff]
    show Quot.mk _ a = Quot.mk _ (.inl (s, x)) ↔ _
    rw [quot_mk_eq_iff, hr]
    refine ⟨fun h => ?_, fun h => h ▸ hr⟩
    rcases a with ⟨s', x'⟩ | y
    · simp only [coneReduce] at h
      split_ifs at h
      exact h
    · simp [coneReduce] at h

end Spectrum

end StableHomotopy

end Canon

end
