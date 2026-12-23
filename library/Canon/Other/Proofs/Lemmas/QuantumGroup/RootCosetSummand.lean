import Canon.Other.Proofs.Algebra.IndecomposableModule
import Canon.Other.Proofs.Lemmas.QuantumGroup.WeightShift
import Canon.Other.Proofs.Lemmas.QuantumGroup.WeightTrace
import Canon.Other.Proofs.Lemmas.QuantumGroup.WeylModule

/-!
# Weights of an indecomposable module

The action moves weights by elements of the root lattice, so the weight spaces of a coset of the
root lattice span a submodule. In an indecomposable module of type one any two weights therefore
differ by an element of the root lattice.

## Main statements

* `Canon.LusztigSpecialisation.exists_sub_eq_rootHom_of_isIndecomposableModule`
-/

noncomputable section

open Finsupp

namespace Canon.LusztigSpecialisation

variable {I : Type*} {D : CartanDatum I} {k : Type*} [Field k] [CharZero k] {ζ : kˣ}
  {V : Type*} [AddCommGroup V] [Module k V] [Module (LusztigSpecialisation D ζ) V]
  [IsScalarTower k (LusztigSpecialisation D ζ) V]

variable (D ζ V) in
/-- The span of the weight spaces with weights in a set. -/
abbrev weightsSpan (S : Set (I → ℤ)) : Submodule k V := ⨆ ν ∈ S, weightSpace D ζ V ν

lemma mem_weightsSpan {S : Set (I → ℤ)} {ν : I → ℤ} (hν : ν ∈ S) {v : V}
    (hv : v ∈ weightSpace D ζ V ν) : v ∈ weightsSpan D ζ V S :=
  Submodule.mem_iSup_of_mem ν (Submodule.mem_iSup_of_mem hν hv)

/-- A set of weights stable under the root lattice gives a stable span of weight spaces. -/
theorem smul_mem_weightsSpan {S : Set (I → ℤ)}
    (hS : ∀ ν ∈ S, ∀ c : I →₀ ℤ, ν + D.weightLattice.rootHom c ∈ S) (u : LusztigSpecialisation D ζ)
    {x : V} (hx : x ∈ weightsSpan D ζ V S) : u • x ∈ weightsSpan D ζ V S := by
  suffices ∀ ν ∈ S, ∀ v ∈ weightSpace D ζ V ν, u • v ∈ weightsSpan D ζ V S by
    let f : V →ₗ[k] V := Algebra.lsmul k k V u
    have hle : weightsSpan D ζ V S ≤ (weightsSpan D ζ V S).comap f :=
      iSup₂_le fun ν hν v hv => this ν hν v hv
    exact hle hx
  intro ν hν v hv
  have hu : u ∈ Submodule.span k (Set.range (ofForm D ζ)) := by rw [span_range_ofForm]; trivial
  induction hu using Submodule.span_induction with
  | mem a ha =>
    obtain ⟨⟨y, hy⟩, rfl⟩ := ha
    induction hy using Algebra.adjoin_induction generalizing ν v with
    | mem y hy =>
      rcases hy with (⟨⟨i, r⟩, rfl⟩ | ⟨⟨i, r⟩, rfl⟩) | ⟨γ, rfl⟩
      · refine mem_weightsSpan ?_ (dividedE_smul_mem_weightSpace_add i hv r)
        convert hS ν hν (single i (r : ℤ)) using 1
        exact funext fun j => by simp [RootDatum.rootHom_single, CartanDatum.weightLattice]
      · refine mem_weightsSpan ?_ (dividedF_smul_mem_weightSpace_sub i hv r)
        convert hS ν hν (single i (-(r : ℤ))) using 1
        exact funext fun j => by
          simp [RootDatum.rootHom_single, CartanDatum.weightLattice, sub_eq_add_neg]
      · rw [show (⟨QuantumGroup.K γ, _⟩ : lusztigForm D) = lusztigForm.K D γ from rfl,
          ofForm_K_smul_of_mem hv γ]
        exact Submodule.smul_mem _ _ (mem_weightsSpan hν hv)
    | algebraMap c =>
      have e : (⟨algebraMap _ (GenericQuantumGroup D) c, Subalgebra.algebraMap_mem _ c⟩ :
          lusztigForm D) = c • 1 :=
        Subtype.ext (by simp [Algebra.algebraMap_eq_smul_one])
      rw [e, ofForm_smul, map_one, smul_assoc, one_smul]
      exact Submodule.smul_mem _ _ (mem_weightsSpan hν hv)
    | add y y' hy hy' h h' =>
      rw [show (⟨y + y', add_mem hy hy'⟩ : lusztigForm D) = ⟨y, hy⟩ + ⟨y', hy'⟩ from rfl, map_add,
        add_smul]
      exact add_mem (h ν hν v hv) (h' ν hν v hv)
    | mul y y' hy hy' h h' =>
      rw [show (⟨y * y', mul_mem hy hy'⟩ : lusztigForm D) = ⟨y, hy⟩ * ⟨y', hy'⟩ from rfl, map_mul,
        mul_smul]
      let f : V →ₗ[k] V := Algebra.lsmul k k V (ofForm D ζ ⟨y, hy⟩)
      have hle : weightsSpan D ζ V S ≤ (weightsSpan D ζ V S).comap f :=
        iSup₂_le fun ν hν v hv => h ν hν v hv
      exact hle (h' ν hν v hv)
  | zero => simp
  | add a b _ _ ha hb => rw [add_smul]; exact add_mem ha hb
  | smul c a _ ha => rw [smul_assoc]; exact Submodule.smul_mem _ c ha

/-- Two weights of an indecomposable module of type one differ by an element of the root
lattice. -/
theorem exists_sub_eq_rootHom_of_isIndecomposableModule (hV : IsTypeOne D ζ V)
    (hind : IsIndecomposableModule (LusztigSpecialisation D ζ) V) {μ ν : I → ℤ}
    (hμ : weightSpace D ζ V μ ≠ ⊥) (hν : weightSpace D ζ V ν ≠ ⊥) :
    ∃ c : I →₀ ℤ, ν - μ = D.weightLattice.rootHom c := by
  by_contra hne
  push Not at hne
  let S : Set (I → ℤ) := {η | ∃ c : I →₀ ℤ, η - μ = D.weightLattice.rootHom c}
  have hS : ∀ η ∈ S, ∀ c : I →₀ ℤ, η + D.weightLattice.rootHom c ∈ S := by
    rintro η ⟨c, hc⟩ c'
    exact ⟨c + c', by rw [map_add, ← hc]; abel⟩
  have hS' : ∀ η ∈ Sᶜ, ∀ c : I →₀ ℤ, η + D.weightLattice.rootHom c ∈ Sᶜ := fun η hη c h => hη (by
    have := hS _ h (-c)
    rwa [map_neg, add_neg_cancel_right] at this)
  let P : Submodule (LusztigSpecialisation D ζ) V :=
    { (weightsSpan D ζ V S).toAddSubmonoid with
      smul_mem' := fun u _ h => smul_mem_weightsSpan hS u h }
  let Q : Submodule (LusztigSpecialisation D ζ) V :=
    { (weightsSpan D ζ V Sᶜ).toAddSubmonoid with
      smul_mem' := fun u _ h => smul_mem_weightsSpan hS' u h }
  have hd : Disjoint (weightsSpan D ζ V S) (weightsSpan D ζ V Sᶜ) :=
    iSupIndep_weightSpace.disjoint_biSup_biSup disjoint_compl_right
  have hc : weightsSpan D ζ V S ⊔ weightsSpan D ζ V Sᶜ = ⊤ := by
    refine top_le_iff.1 ?_
    rw [← (show ⨆ η, weightSpace D ζ V η = ⊤ from hV)]
    refine iSup_le fun η => ?_
    by_cases h : η ∈ S
    · exact le_sup_of_le_left (le_biSup (fun η => weightSpace D ζ V η) h)
    · exact le_sup_of_le_right (le_biSup (fun η => weightSpace D ζ V η) (Set.mem_compl h))
  have hPQ : IsCompl P Q := ⟨Submodule.disjoint_def.2 fun x hx hx' =>
      Submodule.disjoint_def.1 hd x hx hx',
    codisjoint_iff.2 (Submodule.eq_top_iff'.2 fun x => by
      obtain ⟨a, ha, b, hb, rfl⟩ := Submodule.mem_sup.1 (hc.ge (Submodule.mem_top (x := x)))
      exact Submodule.add_mem_sup ha hb)⟩
  rcases hind.2 P Q hPQ with h | h
  · obtain ⟨x, hx, hx0⟩ := (Submodule.ne_bot_iff _).1 hμ
    exact hx0 ((Submodule.eq_bot_iff _).1 h x (mem_weightsSpan (S := S) ⟨0, by simp⟩ hx))
  · obtain ⟨x, hx, hx0⟩ := (Submodule.ne_bot_iff _).1 hν
    exact hx0 ((Submodule.eq_bot_iff _).1 h x (mem_weightsSpan
      (show ν ∈ Sᶜ from fun ⟨c, hc⟩ => hne c hc) hx))

end Canon.LusztigSpecialisation

end
