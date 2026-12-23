import Canon.Subfactor.SmallIndex.Proofs.GroupSpin.Invariant
import Canon.Subfactor.SmallIndex.Proofs.GroupSpin.Projection
import Canon.Lemmas.LambdaLattice.Dual

/-!
# A triply transitive group–subgroup subfactor of five points is not self-dual

For the inclusion `R ^ G ⊆ R ^ S` of a triply transitive action on five points, as for the
alternating and the symmetric group, the standard invariant is not isomorphic to its dual: the
duality would carry a projection of trace `1/5` to one of the same trace one step up.

## Main results

* `Subfactor.Tower.tr_map_eq_of_condR`: a shift of the lattice of a tower preserves the trace.
* `Subfactor.GroupSpin.not_haveIsomorphicStandardInvariants_of_haveDualStandardInvariants`:
  the inclusion and its dual have different standard invariants.
-/

open scoped TensorProduct

universe u v

namespace Subfactor

namespace Tower

variable {H : Type u} [NormedAddCommGroup H] [InnerProductSpace ℂ H] [CompleteSpace H]
  {N M : VonNeumannAlgebra H} {B : Type*} [Ring B] [StarRing B] [Algebra ℂ B] [StarModule ℂ B]
  {T : ℕ → StarSubalgebra ℂ B} {e : ℕ → B} {tr : B →ₗ[ℂ] ℂ}

/-- The horizontal expectation of the lattice of a tower preserves the trace. -/
theorem tr_lattice_condR (hJ : IsJonesTower N M T e tr) (i j : ℕ)
    (x : (lattice hJ).alg i (j + 1)) :
    tr (((lattice hJ).condR i j x : relativeCommutantUnion T) : B) =
      tr ((x : relativeCommutantUnion T) : B) := by
  simpa using tr_lattice_condR_mul hJ i j x (one_mem (T j))

/-- An endomorphism that shifts the algebras and commutes with the horizontal expectations
preserves the trace. -/
theorem tr_map_eq_of_condR (hJ : IsJonesTower N M T e tr)
    (ψ : relativeCommutantUnion T →⋆ₐ[ℂ] relativeCommutantUnion T)
    (hmem : ∀ i j x, x ∈ (lattice hJ).alg i j ↔ ψ x ∈ (lattice hJ).alg (i + 1) (j + 1))
    (hR : ∀ i j (x : (lattice hJ).alg i (j + 1)) (y : (lattice hJ).alg (i + 1) (j + 1 + 1)),
      ψ x = y → ψ ((lattice hJ).condR i j x) = (lattice hJ).condR (i + 1) (j + 1) y) :
    ∀ (k : ℕ) x, x ∈ (lattice hJ).alg 0 k → tr (ψ x : B) = tr (x : B) := by
  intro k
  induction k with
  | zero =>
    intro x hx
    rw [(lattice hJ).alg_eq_bot 0 0 le_rfl, StarSubalgebra.mem_bot] at hx
    obtain ⟨c, rfl⟩ := hx
    rw [AlgHomClass.commutes]
  | succ k ih =>
    intro x hx
    have hy := (hmem 0 (k + 1) x).1 hx
    calc tr (ψ x : B)
        = tr ((lattice hJ).condR 1 (k + 1) ⟨ψ x, hy⟩ : relativeCommutantUnion T) :=
          (tr_lattice_condR hJ 1 (k + 1) ⟨ψ x, hy⟩).symm
      _ = tr (ψ ((lattice hJ).condR 0 k ⟨x, hx⟩) : B) := by
          rw [hR 0 k ⟨x, hx⟩ ⟨ψ x, hy⟩ rfl]
      _ = tr (((lattice hJ).condR 0 k ⟨x, hx⟩ : relativeCommutantUnion T) : B) :=
          ih _ ((lattice hJ).condR 0 k ⟨x, hx⟩).2
      _ = tr (x : B) := tr_lattice_condR hJ 0 k ⟨x, hx⟩

/-- If the lattice of a tower is its own dual, a projection of the commutant of the level `0` in
the level `4` that is orthogonal to `e 1` and `e 2` gives one of the same trace in the commutant
of the level `1` in the level `5` that is orthogonal to `e 2` and `e 3`. The commutants are read
through an injective map `f`. -/
theorem exists_idempotent_of_isDual_self {A : Type*} [Ring A] [StarRing A] [Algebra ℂ A]
    [StarModule ℂ A] (hJ : IsJonesTower N M T e tr) (f : A →⋆ₐ[ℂ] B) (hf : Function.Injective f)
    {s : ℕ → A} (hs : ∀ j, e j = f (s j)) {W W' : StarSubalgebra ℂ A}
    (h₀ : relativeCommutant (T 0) (T 4) = W.map f) (h₁ : relativeCommutant (T 1) (T 5) = W'.map f)
    (hd : (lattice hJ).IsDual (lattice hJ)) {p : A} (hp : p ∈ W) (hpp : p * p = p)
    (hp1 : p * s 1 = 0) (hp2 : p * s 2 = 0) :
    ∃ q ∈ W', q * q = q ∧ q * s 2 = 0 ∧ q * s 3 = 0 ∧ tr (f q) = tr (f p) := by
  obtain ⟨ψ, -, hmem, -, he, hcondR, -⟩ := hd
  have hpU : f p ∈ relativeCommutant (T 0) (T 4) :=
    h₀ ▸ StarSubalgebra.mem_map.2 ⟨p, hp, rfl⟩
  let P' : relativeCommutantUnion T := ⟨f p, relativeCommutant_le_iSup hJ.isAlgebraic 0 4 hpU⟩
  have hP' : P' ∈ (lattice hJ).alg 0 4 := (mem_lattice_alg hJ).2 hpU
  have hψ := (mem_lattice_alg hJ).1 ((hmem 0 4 P').1 hP')
  rw [h₁] at hψ
  obtain ⟨q, hq, hqP⟩ := StarSubalgebra.mem_map.1 hψ
  have hz : ∀ j, 1 ≤ j → p * s j = 0 → q * s (j + 1) = 0 := fun j hj hpj => by
    have h0 : P' * (lattice hJ).e j = 0 := Subtype.ext <| by
      show f p * e j = 0
      rw [hs, ← map_mul, hpj, map_zero]
    have h1 := congrArg (fun z => (ψ z : B)) h0
    simp only [map_mul, map_zero, he j hj, MulMemClass.coe_mul, ZeroMemClass.coe_zero,
      lattice_e, hs, ← hqP] at h1
    exact hf (by rw [map_mul, map_zero, h1])
  refine ⟨q, hq, ?_, hz 1 le_rfl hp1, hz 2 (by omega) hp2, ?_⟩
  · have h0 : P' * P' = P' := Subtype.ext <| by
      show f p * f p = f p
      rw [← map_mul, hpp]
    have h1 := congrArg (fun z => (ψ z : B)) h0
    simp only [map_mul, MulMemClass.coe_mul, ← hqP] at h1
    exact hf (by rw [map_mul, h1])
  · rw [hqP]
    exact tr_map_eq_of_condR hJ ψ hmem hcondR 4 P' hP'

end Tower

namespace GroupSpin

open TensorTower JonesAmplification
open Tower (lattice)

variable {H : Type u} [NormedAddCommGroup H] [InnerProductSpace ℂ H] [CompleteSpace H]
  {G : Type v} [Group G] [Fintype G] {R P Q : VonNeumannAlgebra H}
  {ρ : G →* Equiv.Perm (Fin 5)} {α : G →* (R.toStarSubalgebra ≃⋆ₐ[ℂ] R.toStarSubalgebra)}
  {x₀ : Fin 5} {S : Subgroup G}

/-- The lattice of a triply transitive inclusion of five points is not its own dual. -/
theorem not_isDual_lattice_self (hS : ∀ g, g ∈ S ↔ ρ g x₀ = x₀) (hρ : ∀ i, ∃ g, ρ g x₀ = i)
    (h3 : ∀ a b c a' b' c' : Fin 5, a ≠ b → a ≠ c → b ≠ c → a' ≠ b' → a' ≠ c' → b' ≠ c' →
      ∃ g, ρ g a = a' ∧ ρ g b = b' ∧ ρ g c = c')
    (hα : IsOuterAction R α) (hR : R.IsIIOneFactor) {τ : (H →L[ℂ] H) → ℂ} (hτ : R.IsTrace τ)
    (hP : IsFixedPointAlgebra R α Set.univ P) (hQ : IsFixedPointAlgebra R α (S : Set G) Q) :
    ¬ (lattice (isJonesTower hS hα hR hτ hρ hP hQ)).IsDual
      (lattice (isJonesTower hS hα hR hτ hρ hP hQ)) := by
  intro hd
  obtain ⟨p, hp, hpp, hp1, hp2, htrp⟩ := exists_fixedSpin_four_projection ρ
  have htr' : ∀ t : TensorTower 5, jonesTrace hτ 5 (toAmbient R 5 t) = TensorTower.tr t := fun t => by
    show ampTr TensorTower.tr (traceFunctional hτ) (t ⊗ₜ[ℂ] 1) = _
    rw [ampTr_tmul, traceFunctional_one, mul_one]
  obtain ⟨q, hq, hqq, hq2, hq3, htrq⟩ := Tower.exists_idempotent_of_isDual_self
    (A := TensorTower 5) (isJonesTower hS hα hR hτ hρ hP hQ) (toAmbient R 5)
    (toAmbient_injective hτ) (s := spinJones 5) (fun _ => rfl)
    (relativeCommutant_level_zero (ρ := ρ) hα hR hP 4)
    (relativeCommutant_level_one hS hρ hα hR hP hQ 5) hd hp hpp hp1 hp2
  exact tr_ne_of_mem_fixedSpinOne_five ρ h3 hq hqq hq2 hq3
    ((htr' q).symm.trans (htrq.trans ((htr' p).trans htrp)))

/-- **A triply transitive group–subgroup inclusion of five points and an inclusion with the dual
standard invariant have standard invariants that are not isomorphic.** -/
theorem not_haveIsomorphicStandardInvariants_of_haveDualStandardInvariants
    (hS : ∀ g, g ∈ S ↔ ρ g x₀ = x₀) (hρ : ∀ i, ∃ g, ρ g x₀ = i)
    (h3 : ∀ a b c a' b' c' : Fin 5, a ≠ b → a ≠ c → b ≠ c → a' ≠ b' → a' ≠ c' → b' ≠ c' →
      ∃ g, ρ g a = a' ∧ ρ g b = b' ∧ ρ g c = c')
    (hα : IsOuterAction R α) (hR : R.IsIIOneFactor)
    (hP : IsFixedPointAlgebra R α Set.univ P) (hQ : IsFixedPointAlgebra R α (S : Set G) Q)
    {K : Type*} [NormedAddCommGroup K] [InnerProductSpace ℂ K] [CompleteSpace K]
    {P' Q' : VonNeumannAlgebra K} (hd : HaveDualStandardInvariants P Q P' Q') :
    ¬ HaveIsomorphicStandardInvariants P Q P' Q' := by
  rintro ⟨𝔄, 𝔅, _, _, _, _, _, _, _, _, G₁, G₂, h₁, h₂, hiso⟩
  obtain ⟨τ, hτ⟩ := hR.2.2
  have hG := isStandardInvariant_towerLattice (isJonesTower hS hα hR hτ hρ hP hQ)
  obtain ⟨_, _, _, _, _, _, _, _, _, _, L, L', hL, hL', hdual⟩ := hd
  exact not_isDual_lattice_self hS hρ h3 hα hR hτ hP hQ
    (hdual.congr (StandardInvariantSanity.isomorphic hL hG)
      ((StandardInvariantSanity.isomorphic hL' h₂).trans
        (hiso.symm.trans (StandardInvariantSanity.isomorphic h₁ hG))))

end GroupSpin

end Subfactor
