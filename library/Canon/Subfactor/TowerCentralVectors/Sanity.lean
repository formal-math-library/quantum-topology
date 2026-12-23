import Mathlib
import Canon.Subfactor.TowerCentralVectors
import Canon.Subfactor.TensorPowerToTower.Sanity
import Canon.Subfactor.CentralVectors.Sanity
import Canon.Lemmas.Subfactor.PrincipalGraphTransport
import Canon.Lemmas.Subfactor.TowerLimit

/-!
# Tests for the space `V_k` of central vectors over a Jones tower

The space `towerCentralVectors h k` is the space of `N`-central vectors of the tensor power
`M ⊗_N ⋯ ⊗_N M` with `k` factors, taken inside a Jones tower of `N ⊆ M`.

The properties that the source states with the definition are proved: a vector lies in `V_k`
exactly when Jones's map `θ` sends it into the relative commutant `N' ∩ M_(k - 1)`, and `θ` maps
`V_k` bijectively onto that relative commutant; hence `V_k` has finite dimension, although the
tensor power has not. The vector `1 ⊗ ⋯ ⊗ 1` lies in every `V_k`; in `V_2` it is carried to the
renormalised Jones projection `E 1`. `V_1` is the relative commutant `N' ∩ M` and is never the
whole of `M`.

The space is the one of `Subfactor.centralVectors`, which is defined on the tensor powers of `M`
itself: the isomorphism of `M` onto the level `T 1` of the tower carries one onto the other.
Through it the values of the source are read off: for `N = M` every `V_k` has dimension `1`;
there is a tower of index `2` with `dim V_1 = 1` and `dim V_2 = 2`; and there is a tower of index
`4` in which `V_1` contains the class of an element that is not a scalar.
-/

namespace Subfactor

namespace TowerCentralVectorsSanity

open VonNeumannAlgebra MulOpposite TensorPowerToTowerSanity

open scoped TensorProduct

universe u v

variable {B : Type u} [Ring B] [StarRing B] [Algebra ℂ B] [StarModule ℂ B]
  {H : Type v} [NormedAddCommGroup H] [InnerProductSpace ℂ H] [CompleteSpace H]
  {N M : VonNeumannAlgebra H} {T : ℕ → StarSubalgebra ℂ B} {e : ℕ → B} {tr : B →ₗ[ℂ] ℂ}

/-! ### The definition unfolded -/

/-- A vector lies in `V_k` exactly when `n ξ = ξ n` for every element `n` of the level `T 1`
that lies in `T 0`. -/
theorem mem_towerCentralVectors_iff (h : IsJonesTower N M T e tr) {k : ℕ+}
    (ξ : TensorPower (baseLevel T) k) :
    ξ ∈ towerCentralVectors h k ↔
      ∀ n : T 1, (n : B) ∈ T 0 → (n ⊗ₜ[ℂ] op (1 : T 1)) • ξ = ((1 : T 1) ⊗ₜ[ℂ] op n) • ξ :=
  ⟨fun hξ n hn => hξ ⟨n, hn⟩, fun hξ n => hξ n n.2⟩

/-- The vector `1 ⊗ ⋯ ⊗ 1` lies in `V_k`. -/
theorem tprod_one_mem_towerCentralVectors (h : IsJonesTower N M T e tr) (k : ℕ+) :
    TensorPower.tprod (baseLevel T) k (fun _ => 1) ∈ towerCentralVectors h k :=
  CentralVectorsSanity.tprod_one_mem_centralVectors _ k

/-! ### The map `θ` and the relative commutants -/

/-- **`V_k = θ⁻¹(N' ∩ M_(k - 1))`.** A vector of the tensor power with `k` factors lies in `V_k`
exactly when its image under `θ` lies in the relative commutant of `T 0` in the level `T k`,
Jones's `M_(k - 1)`. -/
theorem mem_towerCentralVectors_iff_mem_relativeCommutant (h : IsJonesTower N M T e tr) (k : ℕ+)
    (ξ : TensorPower (baseLevel T) k) :
    ξ ∈ towerCentralVectors h k ↔
      (tensorPowerToTower h k.natPred ξ : B) ∈ relativeCommutant (T 0) (T k) := by
  have hR : relativeCommutant (T 0) (T (k.natPred + 1)) = relativeCommutant (T 0) (T k) := by
    rw [k.natPred_add_one]
  rw [← hR]
  exact (tensorPowerToTower_mem_relativeCommutant_iff h k.natPred ξ).symm

/-- **`θ` maps `V_k` onto `N' ∩ M_(k - 1)`.** The map `θ` restricts to a bijection of `V_k` onto
the relative commutant of `T 0` in the level `T k`, Jones's `M_(k - 1)`. -/
theorem bijOn_tensorPowerToTower_towerCentralVectors (h : IsJonesTower N M T e tr) (k : ℕ+) :
    Set.BijOn (fun ξ : TensorPower (baseLevel T) k => (tensorPowerToTower h k.natPred ξ : B))
      (towerCentralVectors h k : Set (TensorPower (baseLevel T) k))
      (relativeCommutant (T 0) (T k) : Set B) := by
  have hR : relativeCommutant (T 0) (T (k.natPred + 1)) = relativeCommutant (T 0) (T k) := by
    rw [k.natPred_add_one]
  rw [← hR]
  exact bijOn_tensorPowerToTower_central h k.natPred

/-- **`V_k` has finite dimension.** It has the dimension of the relative commutant
`N' ∩ M_(k - 1)`, which is finite, although the tensor power itself has infinite dimension. -/
theorem finite_towerCentralVectors (h : IsJonesTower N M T e tr) (k : ℕ+) :
    Module.Finite ℂ (towerCentralVectors h k) ∧
      Module.finrank ℂ (towerCentralVectors h k) =
        Module.finrank ℂ (relativeCommutant (T 0) (T k)) ∧
      ¬ Module.Finite ℂ (TensorPower (baseLevel T) k) := by
  have hbij := bijOn_tensorPowerToTower_towerCentralVectors h k
  let f : towerCentralVectors h k →ₗ[ℂ] relativeCommutant (T 0) (T k) :=
    { toFun := fun ξ => ⟨(tensorPowerToTower h k.natPred ξ : B), hbij.mapsTo ξ.2⟩
      map_add' := fun ξ η => Subtype.ext (by
        show ((tensorPowerToTower h k.natPred ((ξ : TensorPower (baseLevel T) k) + η) :
          T (k.natPred + 1)) : B) = _
        rw [map_add]
        rfl)
      map_smul' := fun c ξ => Subtype.ext (by
        show ((tensorPowerToTower h k.natPred (c • (ξ : TensorPower (baseLevel T) k)) :
          T (k.natPred + 1)) : B) = _
        rw [map_smul]
        rfl) }
  have hf : Function.Bijective f :=
    ⟨fun ξ η hξη => Subtype.ext (hbij.injOn ξ.2 η.2
      (congrArg (fun z : relativeCommutant (T 0) (T k) => (z : B)) hξη)), fun z => by
      obtain ⟨ξ, hξ, hz⟩ := hbij.surjOn z.2
      exact ⟨⟨ξ, hξ⟩, Subtype.ext hz⟩⟩
  have hfin : Module.Finite ℂ (relativeCommutant (T 0) (T k)) := h.finite_relativeCommutant k
  refine ⟨Module.Finite.equiv (LinearEquiv.ofBijective f hf).symm,
    (LinearEquiv.ofBijective f hf).finrank_eq, ?_⟩
  exact TensorPower.not_finite _ k (JonesTowerSanity.not_finiteDimensional_level h 1)

/-- **In `V_2` sits the Jones projection.** The vector `1 ⊗ 1` lies in `V_2`, and `θ` carries it
to the renormalised Jones projection `E 1 = δ • e 1`, an element of `N' ∩ M_1`. -/
theorem tprod_one_one_mem_towerCentralVectors (h : IsJonesTower N M T e tr) :
    TensorPower.tprod (baseLevel T) 2 (fun _ => 1) ∈ towerCentralVectors h 2 ∧
      (tensorPowerToTower h 1 (TensorPower.tprod (baseLevel T) 2 (fun _ => 1)) : B) =
        renormalizedProjection h 1 ∧
      (renormalizedProjection h 1 : B) ∈ relativeCommutant (T 0) (T 2) := by
  have h1 := tprod_one_mem_towerCentralVectors h 2
  have h2 : (tensorPowerToTower h 1 (TensorPower.tprod (baseLevel T) 2 (fun _ => 1)) : B) =
      renormalizedProjection h 1 := by
    have h3 : TensorPower.tprod (baseLevel T) 2 (fun _ => (1 : T 1)) =
        TensorPowerSucc.mk (baseLevel T) 1 (FreePower.tprod 1 ![1, 1]) := by
      refine congrArg (TensorPowerSucc.mk (baseLevel T) 1) (congrArg (FreePower.tprod 1) ?_)
      funext i
      fin_cases i <;> rfl
    rw [h3, (tensorPowerToTower_pair_and_triple h 1 1 1).1, OneMemClass.coe_one, one_mul, mul_one]
  refine ⟨h1, h2, ?_⟩
  rw [← h2]
  exact (mem_towerCentralVectors_iff_mem_relativeCommutant h 2 _).1 h1

/-! ### The space of `Subfactor.centralVectors` -/

section Transport

variable {A : Type u} [Ring A] [Algebra ℂ A] {A' : Type v} [Ring A'] [Algebra ℂ A']
  (φ : A ≃ₐ[ℂ] A') {P : Subalgebra ℂ A} {P' : Subalgebra ℂ A'} (hP : ∀ x, φ x ∈ P' ↔ x ∈ P)

/-- An isomorphism of algebras that carries the subalgebra `P` onto `P'` carries the central
vectors of the tensor powers over `P` onto those of the tensor powers over `P'`. -/
theorem map_congr_centralVectors (k : ℕ+) :
    (TensorPower.centralVectors P k).map
        (TensorPowerSucc.congr φ hP k.natPred : TensorPower P k →ₗ[ℂ] TensorPower P' k) =
      TensorPower.centralVectors P' k := by
  have key : ∀ ξ : TensorPower P k, ξ ∈ TensorPower.centralVectors P k ↔
      TensorPowerSucc.congr φ hP k.natPred ξ ∈ TensorPower.centralVectors P' k := by
    intro ξ
    have hmap : ∀ a b : A, TensorPowerSucc.congr φ hP k.natPred ((a ⊗ₜ[ℂ] op b) • ξ) =
        (φ a ⊗ₜ[ℂ] op (φ b)) • TensorPowerSucc.congr φ hP k.natPred ξ := fun a b =>
      TensorPowerSucc.map_tmul_smul (φ : A →ₐ[ℂ] A') (algEquiv_coe_mem φ hP) k.natPred a b ξ
    constructor
    · intro hξ n'
      have hn : φ.symm n' ∈ P := (algEquiv_symm_mem_iff φ hP _).2 n'.2
      have h1 := hmap (φ.symm n') 1
      have h2 := hmap 1 (φ.symm n')
      rw [map_one, φ.apply_symm_apply] at h1 h2
      rw [← h1, ← h2]
      exact congrArg _ (hξ ⟨φ.symm n', hn⟩)
    · intro hξ n
      apply (TensorPowerSucc.congr φ hP k.natPred).injective
      rw [hmap, hmap, map_one]
      exact hξ ⟨φ n, (hP n).2 n.2⟩
  ext η
  rw [Submodule.mem_map_equiv, key, LinearEquiv.apply_symm_apply]

end Transport

/-- **The space of `Subfactor.centralVectors`.** The isomorphism of `M` onto the level `T 1` of
the tower that carries `N` onto `T 0` induces an equivalence of the tensor powers, and this
equivalence carries the space `V_k` of the subfactor `N ⊆ M`, `Subfactor.centralVectors`, onto
the space `V_k` of the tower. -/
theorem exists_map_centralVectors_eq (h : IsJonesTower N M T e tr) :
    ∃ (φ : ↥M.toSubalgebra ≃ₐ[ℂ] ↥(T 1))
      (hφ : ∀ x, φ x ∈ baseLevel T ↔ x ∈ Subalgebra.comap M.toSubalgebra.val N.toSubalgebra),
      ∀ k : ℕ+,
        (centralVectors N M h.isIIOneFactor_fst h.isIIOneFactor_snd h.le h.index_ne_top k).map
            (TensorPowerSucc.congr φ hφ k.natPred :
              TensorPower (Subalgebra.comap M.toSubalgebra.val N.toSubalgebra) k →ₗ[ℂ]
                TensorPower (baseLevel T) k) =
          towerCentralVectors h k := by
  obtain ⟨ι, hι, -⟩ := h.exists_equiv
  exact ⟨ι.toAlgEquiv, fun x => hι x, fun k => map_congr_centralVectors _ _ k⟩

/-- The dimension of `V_k` over the tower is that of the space `V_k` of the subfactor. -/
theorem finrank_towerCentralVectors_eq (h : IsJonesTower N M T e tr) (k : ℕ+) :
    Module.finrank ℂ (towerCentralVectors h k) = Module.finrank ℂ
      (centralVectors N M h.isIIOneFactor_fst h.isIIOneFactor_snd h.le h.index_ne_top k) := by
  obtain ⟨φ, hφ, hk⟩ := exists_map_centralVectors_eq h
  rw [← hk k]
  exact LinearEquiv.finrank_map_eq _ _

/-! ### One factor -/

/-- **`V_1` is `N' ∩ M`.** The class of an element `x` of the level `T 1` lies in `V_1` exactly
when `x` lies in the relative commutant of `T 0` in `T 1`. -/
theorem tprod_mem_towerCentralVectors_one_iff (h : IsJonesTower N M T e tr) (x : T 1) :
    TensorPower.tprod (baseLevel T) 1 ![x] ∈ towerCentralVectors h 1 ↔
      (x : B) ∈ relativeCommutant (T 0) (T 1) := by
  have h1 : TensorPower.tprod (baseLevel T) 1 ![x] ∈ towerCentralVectors h 1 ↔
      x ∈ Subalgebra.centralizer ℂ (baseLevel T : Set (T 1)) :=
    CentralVectorsSanity.tprod_mem_centralVectors_one_iff (baseLevel T) x
  rw [h1, Subalgebra.mem_centralizer_iff, Tower.mem_relativeCommutant_iff]
  constructor
  · intro hx
    exact ⟨x.2, fun s hs => congrArg Subtype.val
      (hx ⟨s, h.isAlgebraic.mono 0 hs⟩ (show (⟨s, h.isAlgebraic.mono 0 hs⟩ : T 1) ∈ baseLevel T from hs))⟩
  · rintro ⟨-, hx⟩ n hn
    exact Subtype.ext (hx (n : B) hn)

/-- **`V_1` is not the whole tensor power.** A factor of type II₁ is not commutative, so some
element of `N` is not central in `M`. -/
theorem towerCentralVectors_one_ne_top (h : IsJonesTower N M T e tr) :
    towerCentralVectors h 1 ≠ ⊤ := by
  obtain ⟨φ, hφ, hk⟩ := exists_map_centralVectors_eq h
  intro htop
  rw [← hk 1, Submodule.map_eq_top_iff] at htop
  exact CentralVectorsSanity.centralVectors_one_ne_top h.isIIOneFactor_fst h.isIIOneFactor_snd
    h.le h.index_ne_top htop

/-! ### Instances -/

/-- **Index `1`.** For a factor of type II₁ in itself every `V_k` has dimension `1`: the central
vectors are the multiples of `1 ⊗ ⋯ ⊗ 1`. -/
theorem finrank_towerCentralVectors_self (h : IsJonesTower M M T e tr) (k : ℕ+) :
    Module.finrank ℂ (towerCentralVectors h k) = 1 := by
  rw [finrank_towerCentralVectors_eq h k]
  exact (CentralVectorsSanity.finrank_centralVectors_self h.isIIOneFactor_snd h.index_ne_top k).2.1

/-- **Index `2`.** There is a Jones tower of a subfactor of index `2`, the fixed points of an
automorphism of order two of the von Neumann algebra of the affine group of the rational line,
in which `V_1` and `V_2` have dimensions `1` and `2`, while every tensor power has infinite
dimension. -/
theorem exists_finrank_towerCentralVectors_index_two :
    ∃ (H : Type) (_ : NormedAddCommGroup H) (_ : InnerProductSpace ℂ H) (_ : CompleteSpace H)
      (N M : VonNeumannAlgebra H) (B : Type) (_ : Ring B) (_ : StarRing B) (_ : Algebra ℂ B)
      (_ : StarModule ℂ B) (T : ℕ → StarSubalgebra ℂ B) (e : ℕ → B) (tr : B →ₗ[ℂ] ℂ)
      (h : IsJonesTower N M T e tr),
      jonesIndex N M = 2 ∧
        (∀ k : ℕ+, ¬ Module.Finite ℂ (TensorPower (baseLevel T) k)) ∧
        Module.finrank ℂ (towerCentralVectors h 1) = 1 ∧
        Module.finrank ℂ (towerCentralVectors h 2) = 2 := by
  obtain ⟨H, i1, i2, i3, N, M, hN, hM, hNM, hfin, hidx, -, h1, h2⟩ :=
    CentralVectorsSanity.exists_isIIOneFactor_finrank_centralVectors
  obtain ⟨B, j1, j2, j3, j4, T, e, tr, h⟩ := exists_isJonesTower_of_jonesIndex_ne_top hN hM hNM hfin
  refine ⟨H, i1, i2, i3, N, M, B, j1, j2, j3, j4, T, e, tr, h, hidx,
    fun k => (finite_towerCentralVectors h k).2.2, ?_, ?_⟩
  · rw [finrank_towerCentralVectors_eq h 1]
    exact h1
  · rw [finrank_towerCentralVectors_eq h 2]
    exact h2

/-- **Index `4`, not irreducible.** There is a Jones tower of a subfactor of index `4`, a factor
of type II₁ inside the matrices of size two over it, in which `V_1` contains the class of an
element that is not a scalar. -/
theorem exists_nonscalar_mem_towerCentralVectors_index_four :
    ∃ (H : Type) (_ : NormedAddCommGroup H) (_ : InnerProductSpace ℂ H) (_ : CompleteSpace H)
      (N M : VonNeumannAlgebra H) (B : Type) (_ : Ring B) (_ : StarRing B) (_ : Algebra ℂ B)
      (_ : StarModule ℂ B) (T : ℕ → StarSubalgebra ℂ B) (e : ℕ → B) (tr : B →ₗ[ℂ] ℂ)
      (h : IsJonesTower N M T e tr) (x : T 1),
      jonesIndex N M = 4 ∧
        TensorPower.tprod (baseLevel T) 1 ![x] ∈ towerCentralVectors h 1 ∧
        ∀ c : ℂ, x ≠ c • (1 : T 1) := by
  obtain ⟨H, i1, i2, i3, N, M, hN, hM, hNM, hfin, x, hidx, hx, hxc⟩ :=
    CentralVectorsSanity.exists_isIIOneFactor_nonscalar_mem_centralVectors
  obtain ⟨B, j1, j2, j3, j4, T, e, tr, h⟩ := exists_isJonesTower_of_jonesIndex_ne_top hN hM hNM hfin
  obtain ⟨φ, hφ, hk⟩ := exists_map_centralVectors_eq h
  refine ⟨H, i1, i2, i3, N, M, B, j1, j2, j3, j4, T, e, tr, h, φ x, hidx, ?_, fun c hc => ?_⟩
  · have h1 : TensorPowerSucc.congr φ hφ 0
        (TensorPower.tprod (Subalgebra.comap M.toSubalgebra.val N.toSubalgebra) 1 ![x]) =
        TensorPower.tprod (baseLevel T) 1 ![φ x] := by
      refine (TensorPowerSucc.map_mk_tprod (φ : ↥M.toSubalgebra →ₐ[ℂ] ↥(T 1))
        (algEquiv_coe_mem φ hφ) 0 _).trans ?_
      refine congrArg (TensorPowerSucc.mk (baseLevel T) 0) (congrArg (FreePower.tprod 0) ?_)
      funext j
      fin_cases j
      rfl
    rw [← hk 1, ← h1]
    exact Submodule.mem_map_of_mem hx
  · refine hxc c (φ.injective ?_)
    rw [hc, map_smul, map_one]

end TowerCentralVectorsSanity

end Subfactor
