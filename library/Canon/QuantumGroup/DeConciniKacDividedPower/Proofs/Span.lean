/-
The Hamiltonian vectors of the quantum coadjoint action span those of the `l`-centre.
-/
import Canon.Lemmas.QuantumGroup.DCK.CoadjointBasics
import Canon.Lemmas.RingTheory.Poisson.HamiltonianSpan
import Canon.QuantumGroup.DualPoissonGroup.Proofs.PoissonGeneration

/-!
# Hamiltonian vectors on the points of `Z₀`

`Z₀` is generated as a Poisson algebra by the `E_i ^ l`, `F_i ^ l`, `K_i ^ (± l)`, and
`{E_i ^ l, F_i ^ l}` is a nonzero multiple of `K_i ^ l - K_i ^ (-l)`, so at every point the
Hamiltonian vector of any element is that of an element of each bracket-closed subspace that
contains the `E_i ^ l` and `F_i ^ l`.

## Main result

* `QuantumGroup.Uq.exists_mem_apply_centralLCenterPoisson_eq`.
-/

noncomputable section

namespace QuantumGroup

namespace Uq

universe u

variable {I : Type u} [Fintype I] [DecidableEq I] {C : CartanDatum I} {ε : ℂˣ} {l : ℕ}
  (hC : C.IsFiniteType) (hl : 1 < l) (hodd : Odd l) (hd : ∀ i, l.Coprime (C.d i))
  (hε : IsPrimitiveRoot (ε : ℂ) l) {w : List I} (hw : C.IsLongestWord w)
include hC hl hodd hd hε hw

/-- The brackets of `E_i ^ l` and `F_i ^ l` with the torus and with each other. -/
theorem centreBracket_generator_pow (i : I) :
    (∀ ν : I →₀ ℤ,
      (∃ a : ℂ, centreBracket (deConciniKacSpecialization.E ℂ C ε i ^ l)
          (deConciniKacSpecialization.K ℂ C ε ((l : ℤ) • ν)) =
        a • (deConciniKacSpecialization.E ℂ C ε i ^ l *
          deConciniKacSpecialization.K ℂ C ε ((l : ℤ) • ν))) ∧
      ∃ a : ℂ, centreBracket (deConciniKacSpecialization.F ℂ C ε i ^ l)
          (deConciniKacSpecialization.K ℂ C ε ((l : ℤ) • ν)) =
        a • (deConciniKacSpecialization.F ℂ C ε i ^ l *
          deConciniKacSpecialization.K ℂ C ε ((l : ℤ) • ν))) ∧
    ∃ c : ℂ, c ≠ 0 ∧
      centreBracket (deConciniKacSpecialization.E ℂ C ε i ^ l)
          (deConciniKacSpecialization.F ℂ C ε i ^ l) =
        c • (deConciniKacSpecialization.K ℂ C ε
            ((l : ℤ) • Finsupp.single i 1) -
          deConciniKacSpecialization.K ℂ C ε
            ((l : ℤ) • -Finsupp.single i 1)) := by
  have hgood := isGoodValue_of_isPrimitiveRoot hC hl hodd hd hε
  obtain ⟨u, hiu⟩ := CartanDatum.IsLongestWord.exists_isLongestWord_cons C hw i
  have h0 : C.wordRoot (i :: u) ⟨0, Nat.succ_pos _⟩ = Finsupp.single i 1 := by
    simp [CartanDatum.wordRoot]
  have hE : deConciniKacSpecialization.posRootVector ℂ C ε (i :: u) ⟨0, Nat.succ_pos _⟩ =
      deConciniKacSpecialization.E ℂ C ε i :=
    (specRootVector_eq_foldr hgood hC _ _).1
  have hF : deConciniKacSpecialization.negRootVector ℂ C ε (i :: u) ⟨0, Nat.succ_pos _⟩ =
      deConciniKacSpecialization.F ℂ C ε i :=
    (specRootVector_eq_foldr hgood hC _ _).2
  refine ⟨fun ν => ?_, ?_⟩
  · have h := centreBracket_rootVector_pow_K hC hl hodd hd hε (i :: u) ⟨0, Nat.succ_pos _⟩ ν
    rw [hE, hF] at h
    exact ⟨⟨_, h.1⟩, ⟨_, h.2⟩⟩
  · obtain ⟨c, hc, h⟩ := exists_centreBracket_posRootVector_negRootVector hC hl hodd hd hε
      (w := i :: u) ⟨0, Nat.succ_pos _⟩
    rw [hE, hF, h0] at h
    exact ⟨c, hc, h⟩

/-- **At a point every Hamiltonian vector of `Z₀` is that of an element of each bracket-closed
subspace containing the `E_i ^ l` and `F_i ^ l`.** -/
theorem exists_mem_apply_centralLCenterPoisson_eq
    (χ : deConciniKacSpecialization.centralLCenter ℂ C ε w l hC hl hodd hε (Or.inl hd)
        →ₐ[ℂ] ℂ)
    (h : deConciniKacSpecialization.centralLCenter ℂ C ε w l hC hl hodd hε (Or.inl hd))
    {T : Submodule ℂ (deConciniKacSpecialization.centralLCenter ℂ C ε w l hC hl hodd hε (Or.inl hd))}
    (hE : ∀ i a, algebraMap (deConciniKacSpecialization.centralLCenter ℂ C ε w l hC hl hodd hε (Or.inl hd))
        (deConciniKacSpecialization ℂ C ε) a =
      deConciniKacSpecialization.E ℂ C ε i ^ l → a ∈ T)
    (hF : ∀ i a, algebraMap (deConciniKacSpecialization.centralLCenter ℂ C ε w l hC hl hodd hε (Or.inl hd))
        (deConciniKacSpecialization ℂ C ε) a =
      deConciniKacSpecialization.F ℂ C ε i ^ l → a ∈ T)
    (hT : ∀ f ∈ T, ∀ g ∈ T, (centralLCenterPoisson hC hl hodd hd hε hw).bracket f g ∈ T) :
    ∃ g ∈ T, ∀ b, χ ((centralLCenterPoisson hC hl hodd hd hε hw).bracket h b) =
      χ ((centralLCenterPoisson hC hl hodd hd hε hw).bracket g b) := by
  have hgood := isGoodValue_of_isPrimitiveRoot hC hl hodd hd hε
  let K : (I →₀ ℤ) → deConciniKacSpecialization ℂ C ε := fun ν =>
    deConciniKacSpecialization.K ℂ C ε ((l : ℤ) • ν)
  let ι : deConciniKacSpecialization.centralLCenter ℂ C ε w l hC hl hodd hε (Or.inl hd)
      →ₐ[ℂ]
      deConciniKacSpecialization ℂ C ε :=
    (Subalgebra.center ℂ (deConciniKacSpecialization ℂ C ε)).val.comp
      (deConciniKacSpecialization.centralLCenter ℂ C ε w l hC hl hodd hε (Or.inl hd)).val
  have hι : Function.Injective ι := fun a b hab => Subtype.ext (Subtype.ext hab)
  let e := centralLCenterEquiv hC hl hodd hd hε (w := w)
  let x : I → deConciniKacSpecialization.centralLCenter ℂ C ε w l hC hl hodd hε (Or.inl hd) := fun i =>
    e ⟨_, (generator_pow_mem_lCenter hC hl hodd hd hε hw i).1⟩
  let y : I → deConciniKacSpecialization.centralLCenter ℂ C ε w l hC hl hodd hε (Or.inl hd) := fun i =>
    e ⟨_, (generator_pow_mem_lCenter hC hl hodd hd hε hw i).2⟩
  let t : (I →₀ ℤ) →
      deConciniKacSpecialization.centralLCenter ℂ C ε w l hC hl hodd hε (Or.inl hd) :=
      fun ν =>
    e ⟨K ν, K_smul_mem_lCenter hgood w ν⟩
  have hKK : ∀ μ ν, K μ * K ν = K (μ + ν) := fun μ ν => by
    simp only [K]
    rw [← specHom_K hgood, ← specHom_K hgood, ← specHom_K hgood, ← map_mul, K_mul_K, smul_add]
  have hK0 : K 0 = 1 := by
    simp only [K]
    rw [smul_zero, ← specHom_K hgood, K_zero, map_one]
  have ht : ∀ μ ν, t μ * t ν = t (μ + ν) := fun μ ν => hι (by
    rw [map_mul]; exact hKK μ ν)
  have ht0 : t 0 = 1 := hι (by rw [map_one]; exact hK0)
  let P := centralLCenterPoisson hC hl hodd hd hε hw
  have hbr : ∀ a b, ι (P.bracket a b) = centreBracket (ι a) (ι b) :=
    algebraMap_centralLCenterPoisson_bracket hC hl hodd hd hε hw
  choose c hc hxy using fun i => (centreBracket_generator_pow hC hl hodd hd hε hw i).2
  refine P.exists_mem_apply_bracket_eq x y (fun i => t (Finsupp.single i 1))
    (fun i => t (-Finsupp.single i 1)) (fun i => by rw [ht, add_neg_cancel, ht0])
    (fun i j => ?_) (fun i j => ?_) (fun i j => hι ?_) c hc (fun i => hι ?_)
    (fun B hB hxB hyB hzB hwB => ?_) χ h (fun i => hE i _ rfl) (fun i => hF i _ rfl) hT
  · obtain ⟨a, ha⟩ :=
      ((centreBracket_generator_pow hC hl hodd hd hε hw j).1 (Finsupp.single i 1)).1
    exact ⟨a, hι (by rw [hbr, map_smul, mul_comm, map_mul]; exact ha)⟩
  · obtain ⟨a, ha⟩ :=
      ((centreBracket_generator_pow hC hl hodd hd hε hw j).1 (Finsupp.single i 1)).2
    exact ⟨a, hι (by rw [hbr, map_smul, mul_comm, map_mul]; exact ha)⟩
  · rw [hbr, map_zero]
    exact centreBracket_K_K hC hl hodd hd hε _ _
  · rw [hbr, map_smul]
    exact hxy i
  · have hK : ∀ ν, t ν ∈ B := fun ν => by
      induction ν using Finsupp.induction_linear with
      | zero => rw [ht0]; exact one_mem B
      | add μ ν hμ hν => rw [← ht]; exact mul_mem hμ hν
      | single i n =>
        induction n using Int.induction_on with
        | zero => rw [Finsupp.single_zero, ht0]; exact one_mem B
        | succ n ih => rw [Finsupp.single_add, ← ht]; exact mul_mem ih (hzB i)
        | pred n ih =>
          rw [sub_eq_add_neg, Finsupp.single_add, ← ht, Finsupp.single_neg (a := i) (1 : ℤ)]
          exact mul_mem ih (hwB i)
    have hle : deConciniKacSpecialization.lCenter ℂ C ε w l ≤ B.map ι :=
      lCenter_le_of_centreBracket_closed hC hl hodd hd hε hw _
        (by rintro _ ⟨a, ha, rfl⟩ _ ⟨b, hb, rfl⟩; exact ⟨_, hB a ha b hb, hbr a b⟩)
        (fun i => ⟨x i, hxB i, rfl⟩) (fun i => ⟨y i, hyB i, rfl⟩) fun ν => ⟨t ν, hK ν, rfl⟩
    refine eq_top_iff.2 fun z _ => ?_
    obtain ⟨b, hb, hbz⟩ := hle (mem_centralLCenter.1 z.2)
    exact hι hbz ▸ hb

end Uq

end QuantumGroup

end
