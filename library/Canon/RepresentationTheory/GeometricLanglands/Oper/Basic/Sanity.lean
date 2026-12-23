import Canon.Lemmas.ComplementaryLemmas.SpecialLinearOper
import Canon.Lemmas.ComplementaryLemmas.SplitOper.Unique
import Canon.RepresentationTheory.GeometricLanglands.Oper.Basic
import Mathlib.Algebra.Polynomial.Derivation
import Mathlib.Data.Complex.Basic
import Mathlib.LinearAlgebra.Determinant

noncomputable section

universe u v w

open Function

section HConnection

variable {k A : Type*} [CommRing k] [CommRing A] [Algebra k A]
  [Module.Invertible A (Derivation k A A)]
  {E : Type*} [AddCommGroup E] [Module A E] {π : E →ₗ[A] Derivation k A A}

/-- Test, `ℏ = 1`: the 1-connections are exactly the `𝒪_X`-linear splittings of `π`
(ordinary connections). -/
theorem HConnection.exists_one_iff (s : Derivation k A A →ₗ[A] E) :
    (∃ D : HConnection π 1, D.toLinearMap = s) ↔ π ∘ₗ s = LinearMap.id := by
  constructor
  · rintro ⟨D, rfl⟩
    simpa using D.anchor_comp
  · intro h
    exact ⟨⟨s, by simpa using h⟩, rfl⟩

/-- Test, `ℏ = 0` (corrected): the 0-connections are exactly the `𝒪_X`-linear maps into
`𝔤_F = ker π` (Higgs fields), not splittings of `π`. -/
theorem HConnection.exists_zero_iff (s : Derivation k A A →ₗ[A] E) :
    (∃ D : HConnection π 0, D.toLinearMap = s) ↔ LinearMap.range s ≤ LinearMap.ker π := by
  rw [LinearMap.range_le_ker_iff]
  constructor
  · rintro ⟨D, rfl⟩
    simpa using D.anchor_comp
  · intro h
    exact ⟨⟨s, by simpa using h⟩, rfl⟩

/-- Non-instance: with zero anchor and `Θ_X ≠ 0` there is no connection (`π ∘ ∇ = id` fails). -/
theorem HConnection.isEmpty_zero_one [Nontrivial (Derivation k A A)] :
    IsEmpty (HConnection (0 : E →ₗ[A] Derivation k A A) (1 : k)) := by
  refine ⟨fun D => ?_⟩
  obtain ⟨ξ, hξ⟩ := exists_ne (0 : Derivation k A A)
  have h := LinearMap.congr_fun D.anchor_comp ξ
  simp only [LinearMap.zero_comp, LinearMap.zero_apply, map_one, one_smul,
    LinearMap.id_apply] at h
  exact hξ h.symm

/-- `ℏ · ∇` is an ℏ-connection for every connection `∇`. -/
theorem HConnection.exists_smul (D : HConnection π 1) (ℏ : k) :
    ∃ D' : HConnection π ℏ, D'.toLinearMap = algebraMap k A ℏ • D.toLinearMap :=
  ⟨⟨algebraMap k A ℏ • D.toLinearMap, LinearMap.ext fun ξ => by
    have h := LinearMap.congr_fun D.anchor_comp ξ
    simp only [LinearMap.comp_apply, map_one, one_smul, LinearMap.id_apply] at h
    simp [h]⟩, rfl⟩

end HConnection

section Opers

open AlgebraicGeometry ComplementaryLemmas

variable {k A P H : Type*} [Field k] [CharZero k] [CommRing A] [Algebra k A] [CommRing P]
  [Algebra k P] [Algebra A P] [IsScalarTower k A P] [CommRing H] [HopfAlgebra k H]
  {F : AffineTorsor k A P H} [Module.Invertible A (Derivation k A A)] {I : Ideal H} {ι : Type*}

/-- The connection of an oper splits the Atiyah sequence (an oper is a `G`-local system). -/
theorem Oper.anchor_apply (O : Oper F I ι) (ξ : Derivation k A A) :
    atiyahModuleAnchor F (O.toLinearMap ξ) = ξ := by
  simpa using LinearMap.congr_fun O.anchor_comp ξ

/-- An ℏ-oper with a simple root never preserves its underlying `B`-bundle (`Θ ≠ 0`). -/
theorem HOper.exists_not_mem_reduction [Nonempty ι] [Nontrivial (Derivation k A A)] {ℏ : k}
    (O : HOper F I ι ℏ) :
    ∃ ξ, (O.toLinearMap ξ : Derivation k P P) ∉ reductionModule F O.bBundle.ideal := by
  by_contra! h
  obtain ⟨i⟩ := ‹Nonempty ι›
  have hz (ξ : Derivation k A A) : O.bBundle.component i ⟨_, O.mem_minusOne ξ⟩ = 0 :=
    (Submodule.Quotient.mk_eq_zero _).2
      ((O.bBundle.mem_iff _ (O.mem_minusOne ξ)).1 (h ξ) i)
  obtain ⟨x, y, hxy⟩ := exists_pair_ne (Derivation k A A)
  exact hxy ((O.bijective_component i).1 ((hz x).trans (hz y).symm))

/-- Without simple roots (`G` a torus) the connection preserves `F_B`. -/
theorem HOper.mem_reduction_of_isEmpty [IsEmpty ι] {ℏ : k} (O : HOper F I ι ℏ)
    (ξ : Derivation k A A) :
    (O.toLinearMap ξ : Derivation k P P) ∈ reductionModule F O.bBundle.ideal :=
  (O.bBundle.mem_iff _ (O.mem_minusOne ξ)).2 fun i => isEmptyElim i

/-- Degenerate case `ℏ = 0`: the connection of a `0`-oper is a Higgs field, it fixes the base. -/
theorem HOper.anchor_eq_zero (O : HOper F I ι (0 : k)) (ξ : Derivation k A A) :
    atiyahModuleAnchor F (O.toLinearMap ξ) = 0 := by
  simpa using LinearMap.congr_fun O.anchor_comp ξ

/-- For `ℏ` a unit, `∇ ↦ ℏ⁻¹ ∇` sends a `G`-ℏ-oper to a `G`-oper on the same `B`-bundle. -/
theorem HOper.exists_oper_of_ne_zero {ℏ : k} (hℏ : ℏ ≠ 0) (O : HOper F I ι ℏ) :
    ∃ O' : Oper F I ι, O'.bBundle = O.bBundle ∧
      O'.toLinearMap = algebraMap k A ℏ⁻¹ • O.toLinearMap := by
  have hc : IsUnit (algebraMap k A ℏ⁻¹) := (IsUnit.mk0 _ (inv_ne_zero hℏ)).map _
  have hm (ξ : Derivation k A A) :
      ((algebraMap k A ℏ⁻¹ • O.toLinearMap) ξ : Derivation k P P) ∈ O.bBundle.minusOne :=
    Submodule.smul_mem _ _ (O.mem_minusOne ξ)
  refine ⟨⟨⟨algebraMap k A ℏ⁻¹ • O.toLinearMap, ?_⟩, O.bBundle, hm, fun i => ?_⟩, rfl, rfl⟩
  · rw [LinearMap.comp_smul, O.anchor_comp, smul_smul, ← map_mul, inv_mul_cancel₀ hℏ]
  · have h (ξ : Derivation k A A) : O.bBundle.component i ⟨_, hm ξ⟩ =
        algebraMap k A ℏ⁻¹ • O.bBundle.component i ⟨_, O.mem_minusOne ξ⟩ := by
      rw [← map_smul]
      rfl
    simp only [h]
    exact hc.smul_bijective.comp (O.bijective_component i)

end Opers

section SpecialLinear

open AlgebraicGeometry ComplementaryLemmas ComplementaryLemmas.TrivialTorsor HopfAlgebra MainEquivalence
open Polynomial TensorProduct

variable (k : Type u) [Field k] [CharZero k] [IsAlgClosed k] (m : ℕ) (A : Type w) [CommRing A]
  [Algebra k A] [Module.FaithfullyFlat k (SpecialLinearFunctions k (m + 1))]

/-- Groups of every rank are covered: the trivial torsor of `SL_{m+1}` over `Spec A` has a reduction
to the upper triangular matrices with the `m` line bundles of the simple roots.
Catalogue: rt-def-oper. -/
theorem OperStructure.nonempty_specialLinear :
    Nonempty (OperStructure (torsor k A (SpecialLinearFunctions k (m + 1)))
      ((specialLinearRootDecomposition k m).borelIdeal (specialLinearBase m)) (Fin m)) :=
  ⟨SpecialLinearOper.operStructure k m A⟩

variable {k m A} [Module.Invertible A (Derivation k A A)]

/-- On the trivial `SL_{m+1}`-torsor over a curve with a coordinate `t`, the `ℏ`-connection
`ℏ d + M dt` is an `ℏ`-oper for the upper triangular matrices exactly when `M` has nothing below the
first subdiagonal and units `ψ_i` on it: `ℏ∂_t + Σ ψ_i f_i + v`.
Catalogue: rt-def-g-oper. -/
theorem HOper.exists_iff_specialLinear (ℏ : k) {d : Derivation k A A}
    (hd : Bijective fun a : A => a • d)
    (x : A ⊗[k] PointDerivation k (SpecialLinearFunctions k (m + 1))) :
    (∃ O : HOper (torsor k A (SpecialLinearFunctions k (m + 1)))
        ((specialLinearRootDecomposition k m).borelIdeal (specialLinearBase m)) (Fin m) ℏ,
      O.toHConnection = connection ℏ (formOf hd x) ∧
        O.bBundle = SpecialLinearOper.operStructure k m A) ↔
    (∀ i j : Fin (m + 1), (j : ℕ) + 1 < i → SpecialLinearOper.matrixOf k m A x i j = 0) ∧
      ∀ i : Fin m, IsUnit (SpecialLinearOper.matrixOf k m A x i.succ i.castSucc) :=
  SpecialLinearOper.exists_hOper_iff_isUnit ℏ hd x

/-- The connection `d + Σ f_i dt` on the affine line is an `SL_{m+1}`-oper.
Catalogue: rt-def-oper. -/
theorem Oper.exists_affineLine_specialLinear [Module.Invertible k[X] (Derivation k k[X] k[X])] :
    ∃ x, (∀ i j : Fin (m + 1),
        SpecialLinearOper.matrixOf k m k[X] x i j = if (i : ℕ) = j + 1 then 1 else 0) ∧
      ∃ O : Oper (torsor k k[X] (SpecialLinearFunctions k (m + 1)))
        ((specialLinearRootDecomposition k m).borelIdeal (specialLinearBase m)) (Fin m),
        O.toHConnection = connection 1 (formOf (bijective_smul_derivative k) x) :=
  SpecialLinearOper.exists_oper_affineLine

/-- The trivial connection `d` on the affine line is no `SL_{m+1}`-oper for the upper triangular
matrices, `m ≠ 0`.
Catalogue: rt-def-oper. -/
theorem Oper.not_exists_trivial_specialLinear [Module.Invertible k[X] (Derivation k k[X] k[X])]
    (hm : m ≠ 0) : ¬ ∃ O : Oper (torsor k k[X] (SpecialLinearFunctions k (m + 1)))
      ((specialLinearRootDecomposition k m).borelIdeal (specialLinearBase m)) (Fin m),
      O.toHConnection = connection 1 0 ∧ O.bBundle = SpecialLinearOper.operStructure k m k[X] :=
  SpecialLinearOper.not_exists_oper_zero hm

end SpecialLinear

section Split

open AlgebraicGeometry ComplementaryLemmas ComplementaryLemmas.TrivialTorsor HopfAlgebra TensorProduct

/-- On the trivial torsor of a split reductive group the `ℏ`-connection `ℏ d + s` is an `ℏ`-oper
for the trivial reduction exactly when `s` has values in the sum of `𝔟` and the lines of the
negatives of the simple roots, and its components `ψ_α` at these lines vanish nowhere.
Catalogue: rt-def-g-oper. -/
theorem HOper.exists_iff_split {k : Type u} [Field k] [CharZero k] {H : Type u} [CommRing H]
    [HopfAlgebra k H] [Algebra.FiniteType k H] [Module.FaithfullyFlat k H]
    [ConnectedSpace (PrimeSpectrum H)] {X : Type u} [AddCommGroup X] [Module.Free ℤ X]
    [Module.Finite ℤ X] {ι : Type v} [Finite ι] {Y : Type u} [AddCommGroup Y]
    {φ : H →ₐc[k] AddMonoidAlgebra k X} {R : RootDatum ι X Y} (F : RootDecomposition φ R)
    (b : R.Base) {A : Type w} [CommRing A] [Algebra k A] [Module.Invertible A (Derivation k A A)]
    (h : IsReductive k H) {κ : Type*} (e : κ ≃ b.support) (ℏ : k)
    (s : Derivation k A A →ₗ[A] A ⊗[k] PointDerivation k H) :
    (∃ O : HOper (torsor k A H) (F.borelIdeal b) κ ℏ,
      O.toHConnection = connection ℏ s ∧ O.bBundle = SplitOper.operStructure F b A h e) ↔
    (∀ ξ, s ξ ∈ (RootFiltration.lower F b).baseChange A) ∧
      ∀ i, Bijective fun ξ => SplitOper.coefficient F A (e i) (s ξ) :=
  SplitOper.exists_hOper_iff F b h e ℏ s

/-- The line bundles of the simple roots are determined by the reduction `F_B`, for the trivial
torsor of a split reductive group over a connected base.
Catalogue: rt-def-oper. -/
theorem OperStructure.exists_equiv_rootKernel {k : Type u} [Field k] [CharZero k] {H : Type u}
    [CommRing H] [HopfAlgebra k H] [Algebra.FiniteType k H] [Module.FaithfullyFlat k H]
    {X : Type u} [AddCommGroup X] [Module.Free ℤ X] {ι : Type v} [Finite ι] {Y : Type u}
    [AddCommGroup Y] {φ : H →ₐc[k] AddMonoidAlgebra k X} {R : RootDatum ι X Y}
    (F : RootDecomposition φ R) (b : R.Base) {A : Type w} [CommRing A] [Algebra k A]
    [ConnectedSpace (PrimeSpectrum A)] {κ κ' : Type*}
    (S : OperStructure (torsor k A H) (F.borelIdeal b) κ)
    (S' : OperStructure (torsor k A H) (F.borelIdeal b) κ')
    (hS : S.ideal = SplitOper.reductionIdeal F b A) (hS' : S'.ideal = S.ideal) :
    ∃ e : κ ≃ κ', ∀ i, S.rootKernel i = S'.rootKernel (e i) := by
  obtain ⟨e, he⟩ := SplitOper.exists_equiv_rootKernel F b S hS
  obtain ⟨e', he'⟩ := SplitOper.exists_equiv_rootKernel F b S' (hS'.trans hS)
  exact ⟨e.trans e'.symm, fun i => by
    rw [he, he', Equiv.trans_apply, Equiv.apply_symm_apply]⟩

end Split

section Linear

variable {k A : Type*} [CommRing k] [CommRing A] [Algebra k A]
  [Module.Invertible A (Derivation k A A)]

variable (k) in
/-- The trivial connection `∇_ξ a = ξ a` on `𝒪_X`. -/
theorem ModuleConnection.exists_trivial :
    ∃ D : ModuleConnection k A A, ∀ ξ a, D.toFun ξ a = ξ a :=
  ⟨{ toFun := fun ξ a => ξ a
     add_left := fun _ _ _ => rfl
     smul_left := fun _ _ _ => rfl
     add_right := fun ξ _ _ => map_add ξ _ _
     leibniz := fun ξ a m => by simp only [smul_eq_mul, Derivation.leibniz]; ring },
    fun _ _ => rfl⟩

/-- A connection is `k`-linear: constants are horizontal. -/
theorem ModuleConnection.map_algebraMap_smul {M : Type*} [AddCommGroup M] [Module A M]
    (D : ModuleConnection k A M) (ξ : Derivation k A A) (c : k) (m : M) :
    D.toFun ξ (algebraMap k A c • m) = algebraMap k A c • D.toFun ξ m := by
  simp [D.leibniz]

/-- For `GL_1`: a line bundle with connection is a `GL_1`-oper (flag `0 ⊂ E`). -/
theorem GLOper.exists_one {M : Type*} [AddCommGroup M] [Module A M] [Module.Invertible A M]
    (D : ModuleConnection k A M) : ∃ O : GLOper k A 1 M, O.toModuleConnection = D := by
  refine ⟨{ toModuleConnection := D, filt := fun i => if i = 0 then ⊥ else ⊤,
             monotone := fun i j hij => ?_, filt_zero := if_pos rfl,
             filt_of_le := fun i hi => if_neg (by omega), gr_invertible := fun i hi => ?_,
             transversal := fun i ξ m _ => by simp,
             nondeg_inj := fun i hi => absurd hi (by omega),
             nondeg_surj := fun i hi => absurd hi (by omega) }, rfl⟩
  · dsimp only
    split_ifs with hi hj
    · exact le_rfl
    · exact bot_le
    · exact absurd (by omega : i = 0) hi
    · exact le_rfl
  · obtain rfl : i = 0 := by omega
    have hb : (⊥ : Submodule A M).comap (⊤ : Submodule A M).subtype = ⊥ := by
      rw [Submodule.comap_bot, Submodule.ker_subtype]
    exact Module.Invertible.congr
      ((LinearEquiv.ofTop _ rfl).symm.trans (Submodule.quotEquivOfEqBot _ hb).symm)

/-- Degenerate case: the module of a `GL_1`-oper is a line bundle. -/
theorem GLOper.invertible_of_one {M : Type*} [AddCommGroup M] [Module A M]
    (O : GLOper k A 1 M) : Module.Invertible A M := by
  have := O.gr_invertible 0 one_pos
  have hb : (O.filt 0).comap (O.filt 1).subtype = ⊥ := by
    rw [O.filt_zero, Submodule.comap_bot, Submodule.ker_subtype]
  exact Module.Invertible.congr
    ((Submodule.quotEquivOfEqBot _ hb).trans (LinearEquiv.ofTop _ (O.filt_of_le 1 le_rfl)))

/-- Non-instance: the trivial connection on `𝒪²` with the flag `𝒪 ⊕ 0` is not a `GL_2`-oper
(the induced `gr_1 → gr_2 ⊗ ω` is zero). -/
theorem GLOper.not_trivial_two [Nontrivial A] :
    ¬ ∃ O : GLOper k A 2 (A × A), (∀ ξ m, O.toFun ξ m = (ξ m.1, ξ m.2)) ∧
      O.filt 1 = LinearMap.range (LinearMap.inl A A A) := by
  rintro ⟨O, hD, h1⟩
  have hm : ((1 : A), (0 : A)) ∈ O.filt (0 + 1) := by rw [zero_add, h1]; exact ⟨1, rfl⟩
  have h := O.nondeg_inj 0 le_rfl _ hm fun ξ => by
    rw [hD, Derivation.map_one_eq_zero, map_zero, zero_add, h1]; exact ⟨0, rfl⟩
  rw [O.filt_zero, Submodule.mem_bot, Prod.mk_eq_zero] at h
  exact one_ne_zero h.1

/-- The volume form of an `SL_n`-oper is nonzero. -/
theorem SLOper.vol_ne_zero [Nontrivial A] {n : ℕ} {M : Type*} [AddCommGroup M] [Module A M]
    (O : SLOper k A n M) : O.vol ≠ 0 := by
  intro h
  obtain ⟨a, _, hu⟩ := O.vol_generates 0
  have h0 := hu 0 (by simp [h])
  have h1 := hu 1 (by simp [h])
  exact zero_ne_one (h0.trans h1.symm)

/-- On `𝒪_X` with `vol = id`, horizontality forces the trivial connection. -/
theorem SLOper.toFun_eq_of_vol {O : SLOper k A 1 A} (hv : ∀ m, O.vol m = m 0)
    (ξ : Derivation k A A) (a : A) : O.toFun ξ a = ξ a := by
  have h := O.vol_horizontal ξ (fun _ => a)
  simp only [hv, Fin.sum_univ_one, update_self] at h
  exact h.symm

end Linear

section AffineLine

open Polynomial

/-- `Θ_{𝔸¹}` is free on `∂_X`: every vector field is `ξ(X) ∂_X`. -/
theorem Oper.affineLine_derivation_eq (ξ : Derivation ℂ ℂ[X] ℂ[X]) :
    ξ = ξ X • derivative' :=
  derivation_ext (by simp)

/-- `ξ ↦ ξ(X)`, the coordinate `Θ_{𝔸¹} ≅ 𝒪` dual to `dX`. -/
def Oper.affineLineDX : Derivation ℂ ℂ[X] ℂ[X] →ₗ[ℂ[X]] ℂ[X] where
  toFun ξ := ξ X
  map_add' _ _ := rfl
  map_smul' _ _ := rfl

/-- `ξ ↦ ξ(X)` is an isomorphism `Θ_{𝔸¹} → 𝒪`. -/
theorem Oper.bijective_affineLineDX : Bijective Oper.affineLineDX :=
  ⟨fun ξ η h => derivation_ext h, fun a => ⟨a • derivative', by simp [Oper.affineLineDX]⟩⟩

/-- `𝔸¹` is a curve, `Θ_{𝔸¹} ≅ 𝒪` is a line bundle. -/
instance Oper.invertible_affineLine : Module.Invertible ℂ[X] (Derivation ℂ ℂ[X] ℂ[X]) :=
  Module.Invertible.congr (LinearEquiv.ofBijective _ Oper.bijective_affineLineDX).symm

/-- The trivial connection `d` on the trivial `GL_1`-torsor over `𝔸¹`: Atiyah algebroid
`E = Θ ⊕ 𝒪`, anchor the projection, `∇ ξ = (ξ, 0)`. -/
def HConnection.trivialAffineLine :
    HConnection (LinearMap.fst ℂ[X] (Derivation ℂ ℂ[X] ℂ[X]) ℂ[X]) (1 : ℂ) where
  toLinearMap := LinearMap.inl _ _ _
  anchor_comp := LinearMap.ext fun ξ => by simp

/-- The Airy connection `d + (X e + f) dX` on `𝒪²` over `𝔸¹`. -/
def ModuleConnection.airy : ModuleConnection ℂ ℂ[X] (ℂ[X] × ℂ[X]) where
  toFun ξ m := (ξ m.1 + X * ξ X * m.2, ξ m.2 + ξ X * m.1)
  add_left ξ η m := by refine Prod.ext ?_ ?_ <;> simp <;> ring
  smul_left a ξ m := by refine Prod.ext ?_ ?_ <;> simp <;> ring
  add_right ξ m m' := by refine Prod.ext ?_ ?_ <;> simp <;> ring
  leibniz ξ a m := by refine Prod.ext ?_ ?_ <;> simp [Derivation.leibniz] <;> ring

/-- The flag `0 ⊂ 𝒪 ⊕ 0 ⊂ 𝒪²` of the Airy `GL_2`-oper. -/
def Oper.airyFilt : ℕ → Submodule ℂ[X] (ℂ[X] × ℂ[X])
  | 0 => ⊥
  | 1 => LinearMap.ker (LinearMap.snd ℂ[X] ℂ[X] ℂ[X])
  | _ + 2 => ⊤

/-- The Airy `GL_2`-oper on `𝔸¹`: `𝒪²` with the Airy connection and the flag `𝒪 ⊕ 0`. -/
def GLOper.airy : GLOper ℂ ℂ[X] 2 (ℂ[X] × ℂ[X]) where
  toModuleConnection := ModuleConnection.airy
  filt := Oper.airyFilt
  monotone := monotone_nat_of_le_succ fun
    | 0 => bot_le
    | 1 => le_top
    | _ + 2 => le_rfl
  filt_zero := rfl
  filt_of_le i hi := by
    obtain ⟨j, rfl⟩ : ∃ j, i = j + 2 := ⟨i - 2, by omega⟩
    rfl
  gr_invertible
    | 0, _ => by
      let g : Oper.airyFilt 1 →ₗ[ℂ[X]] ℂ[X] := LinearMap.fst _ _ _ ∘ₗ Submodule.subtype _
      have hg : Surjective g := fun a => ⟨⟨(a, 0), rfl⟩, rfl⟩
      have hker : (Oper.airyFilt 0).comap (Oper.airyFilt 1).subtype = LinearMap.ker g := by
        rw [show Oper.airyFilt 0 = ⊥ from rfl, Submodule.comap_bot, Submodule.ker_subtype, eq_comm,
          LinearMap.ker_eq_bot]
        rintro ⟨⟨a, b⟩, hb⟩ ⟨⟨a', b'⟩, hb'⟩ h
        change b = 0 at hb
        change b' = 0 at hb'
        change a = a' at h
        subst hb hb' h
        rfl
      exact Module.Invertible.congr
        ((Submodule.quotEquivOfEq _ _ hker).trans (g.quotKerEquivOfSurjective hg)).symm
    | 1, _ => by
      let g : Oper.airyFilt 2 →ₗ[ℂ[X]] ℂ[X] := LinearMap.snd _ _ _ ∘ₗ Submodule.subtype _
      have hg : Surjective g := fun a => ⟨⟨(0, a), Submodule.mem_top⟩, rfl⟩
      have hker : (Oper.airyFilt 1).comap (Oper.airyFilt 2).subtype = LinearMap.ker g := by
        exact (LinearMap.ker_comp _ _).symm
      exact Module.Invertible.congr
        ((Submodule.quotEquivOfEq _ _ hker).trans (g.quotKerEquivOfSurjective hg)).symm
    | _ + 2, h => absurd h (by omega)
  transversal
    | 0, ξ, m, hm => by
      obtain rfl : m = 0 := (Submodule.mem_bot _).mp hm
      simp [Oper.airyFilt, ModuleConnection.airy]
    | 1, _, _, _ => Submodule.mem_top
    | _ + 2, _, _, _ => Submodule.mem_top
  nondeg_inj
    | 0, _, m, hm, h => by
      have h1 := h derivative'
      simp only [Oper.airyFilt, LinearMap.mem_ker, LinearMap.snd_apply, ModuleConnection.airy]
        at hm h1
      simp only [hm, derivative'_apply, derivative_X, one_mul, map_zero, zero_add] at h1
      exact (Submodule.mem_bot _).mpr (Prod.ext h1 hm)
    | _ + 1, h, _, _, _ => absurd h (by omega)
  nondeg_surj
    | 0, _, φ => by
      obtain ⟨⟨⟨a, b⟩, hab⟩, hx⟩ := Submodule.Quotient.mk_surjective _ (φ derivative')
      refine ⟨(b, 0), by simp [Oper.airyFilt], fun ξ => ⟨Submodule.mem_top, ?_⟩⟩
      rw [Oper.affineLine_derivation_eq ξ, map_smul, ← hx, ← Submodule.Quotient.mk_smul,
        Submodule.Quotient.eq]
      refine Submodule.mem_comap.mpr (LinearMap.mem_ker.mpr ?_)
      simp [ModuleConnection.airy]
    | _ + 1, h, _ => absurd h (by omega)

/-- The determinant of `𝒪²` in coordinates. -/
theorem Oper.finTwoProd_det_apply (m : Fin 2 → ℂ[X] × ℂ[X]) :
    (Module.Basis.finTwoProd ℂ[X]).det m = (m 0).1 * (m 1).2 - (m 1).1 * (m 0).2 := by
  rw [Module.Basis.det_apply, Matrix.det_fin_two]
  simp [Module.Basis.toMatrix_apply]

/-- The Airy `SL_2`-oper on `𝔸¹`: the Airy `GL_2`-oper with `vol = det`, horizontal since the
connection matrix `(0 X; 1 0)` is traceless. -/
def SLOper.airy : SLOper ℂ ℂ[X] 2 (ℂ[X] × ℂ[X]) where
  toGLOper := GLOper.airy
  vol := (Module.Basis.finTwoProd ℂ[X]).det
  vol_generates φ := ⟨φ (Module.Basis.finTwoProd ℂ[X]), φ.eq_smul_basis_det _, fun a ha => by
    rw [ha]; simp [Module.Basis.det_self]⟩
  vol_horizontal ξ m := by
    simp [Oper.finTwoProd_det_apply, Fin.sum_univ_two, GLOper.airy, ModuleConnection.airy,
      Derivation.leibniz]
    ring

end AffineLine

end
