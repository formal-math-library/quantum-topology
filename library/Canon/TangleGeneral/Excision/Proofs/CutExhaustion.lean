import Canon.CobordismLow.Structured.Proofs.Continuous.FieldMember
import Canon.TangleGeneral.Excision.Proofs.Margins.Windows
import Canon.TangleGeneral.Excision.Proofs.SmallBase
import Canon.TangleGeneral.Excision.Proofs.TrimPieces
import Canon.TangleGeneral.Local.Proofs.Trimming.Exhaustion

/-!
# Exhaustion of the families of a cut model

A family over a simplex, halved, lies in a compact part of itself.  So let properties of the points
of members be kept by new intervals, be open in families, form a directed system, and let each
point of a family have one of them.  Then the points of a halved family all have one property, and
the families whose points all have one of them include into all families by a weak equivalence in
each space.

## Main results

* `TangleGeneral.Excision.CutModel.exists_forall_halved_mem`: a halved family in a directed cover.
* `TangleGeneral.Excision.CutModel.isWeakEquivalence_iUnion_memberSub`: exhaustion.
-/

open CategoryTheory Simplicial Opposite Set Canon.Bordism HigherBord
open CobordismLow (totalSet)
open CobordismLow.Tower (halfScale)

noncomputable section

namespace TangleGeneral.Excision.CutModel

variable {n N : ℕ} {M : CutModel n N}

/-- The points of a halved family lie in one member of a directed open cover of those of the
family. -/
theorem exists_forall_halved_mem {K : Fin N → ℕ} {l : ℕ} (v : (M.level K) _⦋l⦌) {ι : Type*}
    [Nonempty ι] {O : ι → Set (totalSet fun s ↦ M.base (v.1 s))} (hO : ∀ j, IsOpen (O j))
    (hdir : Directed (· ⊆ ·) O) (hcov : ∀ p, ∃ j, p ∈ O j) :
    ∃ j, ∀ p : totalSet (fun s ↦ M.base (v.1 s)),
      p.1.1 ∈ (M.base ((trimFamily (halfScale l) v).1 p.1.2)).union → p ∈ O j := by
  let c := closedWindow (L := op ⦋l⦌) v (halfScale l) (1 / 2) N
    (fun _ ↦ ContinuousMap.const _ 0) fun _ ↦ ContinuousMap.const _ 0
  have hc : IsCompact c := isCompact_closedWindow _ _ (by norm_num) (by norm_num) _ _ _
  have hcT : c ⊆ totalSet (fun s ↦ M.base (v.1 s)) := fun p hp ↦ mem_iUnion.2 ⟨0, hp.1⟩
  have hT : IsCompact (Subtype.val ⁻¹' c : Set (totalSet fun s ↦ M.base (v.1 s))) :=
    Topology.IsInducing.subtypeVal.isCompact_iff.2 <| by
      rw [Subtype.image_preimage_coe,
        inter_eq_right.2 hcT]
      exact hc
  obtain ⟨j, hj⟩ := hT.elim_directed_cover O hO (fun p _ ↦ mem_iUnion.2 (hcov p)) hdir
  refine ⟨j, fun p hp ↦ hj ?_⟩
  change p.1.1 ∈ (M.base (M.trimMember _ _)).union at hp
  rw [M.base_regrid] at hp
  obtain ⟨β, hβ, hin⟩ := mem_iUnion.1 hp
  obtain rfl : β = 0 := Subsingleton.elim β 0
  exact ⟨hβ, fun i ↦ Ioo_subset_Icc_self (hin i), le_rfl, fun i hi ↦ absurd i.2 (not_lt.2 hi)⟩

variable {ι : Type*} {Q : ι → ∀ {K : Fin N → ℕ}, M.Member K →
  Canon.Bordism.Ambient N → Prop}

/-- A property of the points of a member which new intervals keep is kept on all points. -/
theorem forall_mem_regrid (hQ : ∀ j {K K' : Fin N → ℕ} (lo hi : ∀ i, Fin (K' i + 1) → ℝ)
      (μ : M.Member K) (e : Canon.Bordism.Ambient N), e ∈ timesInside lo hi → Q j μ e →
        Q j (M.regrid lo hi μ) e)
    {j : ι} {K K' : Fin N → ℕ} (lo hi : ∀ i, Fin (K' i + 1) → ℝ) (μ : M.Member K)
    (h : ∀ e ∈ (M.base μ).union, Q j μ e) :
    ∀ e ∈ (M.base (M.regrid lo hi μ)).union, Q j (M.regrid lo hi μ) e := by
  intro e he
  rw [M.base_regrid] at he
  obtain ⟨β, hβ, hin⟩ := mem_iUnion.1 he
  exact hQ j lo hi μ e hin (h e (mem_iUnion.2 ⟨β, hβ⟩))

variable [Nonempty ι] in
/-- **Exhaustion.** For a directed system of open properties of points which new intervals keep
and one of which each point of a family has, the families whose points all have one of them
include into all families by a weak equivalence in each space. -/
theorem isWeakEquivalence_iUnion_memberSub
    (hQ : ∀ j {K K' : Fin N → ℕ} (lo hi : ∀ i, Fin (K' i + 1) → ℝ) (μ : M.Member K)
      (e : Canon.Bordism.Ambient N), e ∈ timesInside lo hi → Q j μ e → Q j (M.regrid lo hi μ) e)
    (hopen : ∀ j {K : Fin N → ℕ} {l : ℕ} (v : (M.level K) _⦋l⦌),
      IsOpen (Set.ofPred fun p : ↥(totalSet fun s ↦ M.base (v.1 s)) ↦ Q j (v.1 p.1.2) p.1.1))
    (hdir : ∀ i j, ∃ m, ∀ {K : Fin N → ℕ} (μ : M.Member K) (e : Canon.Bordism.Ambient N),
      (Q i μ e → Q m μ e) ∧ (Q j μ e → Q m μ e))
    (hcov : ∀ {K : Fin N → ℕ} {l : ℕ} (v : (M.level K) _⦋l⦌),
      ∀ p : totalSet (fun s ↦ M.base (v.1 s)), ∃ j, Q j (v.1 p.1.2) p.1.1)
    (d : (Fin N → SimplexCategory)ᵒᵖ) :
    Canon.IsWeakEquivalence ((Local.Sub.iUnion fun j ↦
      M.memberSub (fun μ ↦ ∀ e ∈ (M.base μ).union, Q j μ e) (forall_mem_regrid hQ)).ι.app d) := by
  refine Local.Trimming.isWeakEquivalence_iUnion_ι_of_halve (T := M.trimming) _
    (fun j ↦ isTrimClosed_of_isHereditary (isHereditary_memberSub _)) (fun {d l} v ↦ ?_) d
  obtain ⟨j, hj⟩ := exists_forall_halved_mem (l := l) v
    (O := fun j ↦ {p | Q j (v.1 p.1.2) p.1.1}) (fun j ↦ hopen j v)
    (fun i j ↦ (hdir i j).imp fun m h ↦ ⟨fun p ↦ (h _ _).1, fun p ↦ (h _ _).2⟩) (hcov v)
  refine ⟨j, fun s e he ↦ ?_⟩
  change e ∈ (M.base (M.trimMember _ _)).union at he
  have he' := he
  rw [M.base_regrid] at he'
  obtain ⟨β, hβ, hin⟩ := mem_iUnion.1 he'
  exact hQ j _ _ _ e hin (hj ⟨(e, s), mem_iUnion.2 ⟨β, hβ⟩⟩ he)

end TangleGeneral.Excision.CutModel
