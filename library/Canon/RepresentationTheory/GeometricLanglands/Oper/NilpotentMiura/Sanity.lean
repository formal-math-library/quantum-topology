import Canon.RepresentationTheory.GeometricLanglands.Oper.NilpotentMiura
import Mathlib.Algebra.DualNumber
import Mathlib.Algebra.Polynomial.Degree.Operations
import Mathlib.GroupTheory.GroupAction.ConjAct
import Mathlib.LinearAlgebra.Matrix.Adjugate
import Mathlib.LinearAlgebra.Matrix.NonsingularInverse

namespace NilpotentMiuraSanity

open FlagVariety ConjAct

section Model

variable (R : Type*) [CommRing R]

/-- `GL₂(R)` acting on `M₂(R)` by conjugation. -/
abbrev GL2 : Type _ := ConjAct (Matrix (Fin 2) (Fin 2) R)ˣ

/-- The upper triangular Borel `B ≤ GL₂(R)`. -/
def borel : Subgroup (GL2 R) where
  carrier := {g | ((ofConjAct g : (Matrix (Fin 2) (Fin 2) R)ˣ) : Matrix (Fin 2) (Fin 2) R) 1 0 = 0}
  mul_mem' {a b} ha hb := by
    change ((ofConjAct a : (Matrix (Fin 2) (Fin 2) R)ˣ) : Matrix (Fin 2) (Fin 2) R) 1 0 = 0 at ha
    change ((ofConjAct b : (Matrix (Fin 2) (Fin 2) R)ˣ) : Matrix (Fin 2) (Fin 2) R) 1 0 = 0 at hb
    change ((ofConjAct (a * b) : (Matrix (Fin 2) (Fin 2) R)ˣ) : Matrix (Fin 2) (Fin 2) R) 1 0 = 0
    rw [map_mul, Units.val_mul, Matrix.mul_apply, Fin.sum_univ_two, ha, hb]; ring
  one_mem' := by
    change ((ofConjAct (1 : GL2 R) : (Matrix (Fin 2) (Fin 2) R)ˣ) :
      Matrix (Fin 2) (Fin 2) R) 1 0 = 0
    simp
  inv_mem' {a} ha := by
    change ((ofConjAct a : (Matrix (Fin 2) (Fin 2) R)ˣ) : Matrix (Fin 2) (Fin 2) R) 1 0 = 0 at ha
    change ((ofConjAct a⁻¹ : (Matrix (Fin 2) (Fin 2) R)ˣ) : Matrix (Fin 2) (Fin 2) R) 1 0 = 0
    rw [map_inv, Matrix.coe_units_inv, Matrix.inv_def, Matrix.adjugate_fin_two]
    simp [ha]

/-- The upper triangular matrices `𝔟`. -/
def upperTri : Set (Matrix (Fin 2) (Fin 2) R) := {x | x 1 0 = 0}

/-- The strictly upper triangular matrices `𝔫`. -/
def strictUpper : Set (Matrix (Fin 2) (Fin 2) R) := {x | x 1 0 = 0 ∧ x 0 0 = 0 ∧ x 1 1 = 0}

variable {R} in
/-- The residue line `a ↦ a E₁₂` (a family of nilpotent residues). -/
def resLine (a : R) : Matrix (Fin 2) (Fin 2) R := !![0, a; 0, 0]

/-- The lower unipotent `1 + a E₂₁`. -/
def lowerUnit (a : R) : (Matrix (Fin 2) (Fin 2) R)ˣ where
  val := !![1, 0; a, 1]
  inv := !![1, 0; -a, 1]
  val_inv := by rw [Matrix.mul_fin_two, Matrix.one_fin_two]; simp
  inv_val := by rw [Matrix.mul_fin_two, Matrix.one_fin_two]; simp

/-- The representative `ẇ₀ = !![0, 1; 1, 0]` of the longest Weyl element. -/
def w0Unit : (Matrix (Fin 2) (Fin 2) R)ˣ where
  val := !![0, 1; 1, 0]
  inv := !![0, 1; 1, 0]
  val_inv := by rw [Matrix.mul_fin_two, Matrix.one_fin_two]; simp
  inv_val := by rw [Matrix.mul_fin_two, Matrix.one_fin_two]; simp

/-- Representatives `W = S₂ → GL₂`, `1 ↦ 1`, `s ↦ ẇ₀`. -/
def lift (w : Equiv.Perm (Fin 2)) : GL2 R := if w = 1 then 1 else toConjAct (w0Unit R)

variable {R}

lemma mem_borel (g : GL2 R) :
    g ∈ borel R ↔
      ((ofConjAct g : (Matrix (Fin 2) (Fin 2) R)ˣ) : Matrix (Fin 2) (Fin 2) R) 1 0 = 0 :=
  Iff.rfl

lemma lowerUnit_val (a : R) : ((lowerUnit R a : (Matrix (Fin 2) (Fin 2) R)ˣ) :
    Matrix (Fin 2) (Fin 2) R) = !![1, 0; a, 1] := rfl

lemma lowerUnit_inv (a : R) : (↑(lowerUnit R a)⁻¹ : Matrix (Fin 2) (Fin 2) R) = !![1, 0; -a, 1] :=
  rfl

lemma resLine_zero : resLine (0 : R) = 0 := by
  ext i j; fin_cases i <;> fin_cases j <;> simp [resLine]

lemma inv_smul (u : (Matrix (Fin 2) (Fin 2) R)ˣ) (x : Matrix (Fin 2) (Fin 2) R) :
    (toConjAct u)⁻¹ • x =
      (↑u⁻¹ : Matrix (Fin 2) (Fin 2) R) * x * (u : Matrix (Fin 2) (Fin 2) R) := by
  rw [units_smul_def]; simp

lemma mk_ne_one {u : (Matrix (Fin 2) (Fin 2) R)ˣ} (hu : (u : Matrix (Fin 2) (Fin 2) R) 1 0 ≠ 0) :
    ((toConjAct u : GL2 R) : GL2 R ⧸ borel R) ≠ ((1 : GL2 R) : GL2 R ⧸ borel R) := by
  intro h
  rw [QuotientGroup.eq, mul_one, inv_mem_iff, mem_borel, ofConjAct_toConjAct] at h
  exact hu h

lemma zero_mem (y : GL2 R ⧸ borel R) :
    (y, (0 : Matrix (Fin 2) (Fin 2) R)) ∈ thickenedSpringerFamily (borel R) (upperTri R)
      (strictUpper R) := by
  obtain ⟨g, rfl⟩ := QuotientGroup.mk_surjective y
  exact ⟨by simp [strictUpper], g, rfl, by simp [upperTri]⟩

end Model

lemma eps_ne_zero : (DualNumber.eps : DualNumber ℚ) ≠ 0 := fun h ↦ by
  simpa using congrArg TrivSqZeroExt.snd h

/-- The deformed flag `(1 + εE₂₁)B` over `ℚ[ε]`. -/
def epsFlag : GL2 (DualNumber ℚ) ⧸ borel (DualNumber ℚ) :=
  ((toConjAct (lowerUnit _ DualNumber.eps) : GL2 (DualNumber ℚ)) : GL2 _ ⧸ borel _)

/-- The base flag `B`. -/
def baseFlag (R : Type*) [CommRing R] : GL2 R ⧸ borel R := ((1 : GL2 R) : GL2 R ⧸ borel R)

/-- The flag `ẇ₀B`, in generic position with `B`. -/
def oppFlag : GL2 ℚ ⧸ borel ℚ := ((toConjAct (w0Unit ℚ) : GL2 ℚ) : GL2 ℚ ⧸ borel ℚ)

/-- Over `ℚ[ε]`, the fibre of `Ln~~` over the regular nilpotent `e` contains the flag
`(1 + εE₂₁)B ≠ B`: the thickened Springer fibre is the double point, not a reduced point. -/
theorem thickened_fibre_double_point :
    (epsFlag, resLine (1 : DualNumber ℚ)) ∈
      thickenedSpringerFamily (borel _) (upperTri _) (strictUpper _) ∧
    epsFlag ≠ baseFlag (DualNumber ℚ) := by
  refine ⟨⟨by simp [strictUpper, resLine], toConjAct (lowerUnit _ DualNumber.eps), rfl, ?_⟩,
    mk_ne_one (u := lowerUnit _ DualNumber.eps) (by simpa [lowerUnit_val] using eps_ne_zero)⟩
  rw [inv_smul, lowerUnit_inv, lowerUnit_val]
  simp [upperTri, resLine, DualNumber.eps_mul_eps]

/-- The fibre of `Ln~~` over `0 ∈ 𝔫` is the whole flag variety. -/
theorem thickened_fibre_zero (R : Type*) [CommRing R] (y : GL2 R ⧸ borel R) :
    (y, 0) ∈ thickenedSpringerFamily (borel R) (upperTri R) (strictUpper R) :=
  zero_mem y

/-- `f = E₂₁ ∉ 𝔫`, so `(ẇ₀B, f)` is not in `Ln~~`, although `f ∈ Ad(ẇ₀)𝔟` (a point of `𝔤̃`). -/
theorem not_mem_thickened_lower :
    (oppFlag, (!![0, 0; 1, 0] : Matrix (Fin 2) (Fin 2) ℚ)) ∉
      thickenedSpringerFamily (borel ℚ) (upperTri ℚ) (strictUpper ℚ) := by
  rintro ⟨h, -⟩
  simp [strictUpper] at h

/-- `Ln~~` is the library's Grothendieck alteration over `𝔫`, `nilpotentAlteration 𝔫 𝔟`, with its
factors swapped. -/
theorem thickenedSpringerFamily_eq_nilpotentAlteration {G 𝔤 : Type*} [Group G] [MulAction G 𝔤]
    (B : Subgroup G) (𝔟 𝔫 : Set 𝔤) :
    thickenedSpringerFamily B 𝔟 𝔫 = Prod.swap ⁻¹' nilpotentAlteration (B := B) 𝔫 𝔟 :=
  rfl

/-- Over the oper with residue `e`, `MOp'^0` contains the thickened Springer point `(1 + εE₂₁)B`. -/
theorem thickenedMiuraOpers_double_point :
    ((1 : DualNumber ℚ), (epsFlag, resLine (1 : DualNumber ℚ))) ∈
      thickenedMiuraOpers resLine (borel _) (upperTri _) (strictUpper _) :=
  ⟨thickened_fibre_double_point.1, rfl⟩

/-- The point `(B, e)` of `Ln~~` does not lie over the oper with residue `0`. -/
theorem not_mem_thickenedMiuraOpers :
    ((0 : ℚ), (baseFlag ℚ, resLine (1 : ℚ))) ∉
      thickenedMiuraOpers resLine (borel ℚ) (upperTri ℚ) (strictUpper ℚ) := by
  rintro ⟨-, h⟩
  have := congrArg (fun M : Matrix (Fin 2) (Fin 2) ℚ ↦ M 0 1) h
  simp [resLine] at this

/-- Over an oper with residue `0`, the fibre of `MOp'^0` is the whole flag variety. -/
theorem thickenedMiuraOpers_zero (y : GL2 ℚ ⧸ borel ℚ) :
    ((0 : ℚ), (y, resLine (0 : ℚ))) ∈
      thickenedMiuraOpers resLine (borel ℚ) (upperTri ℚ) (strictUpper ℚ) :=
  ⟨by rw [resLine_zero]; exact zero_mem y, rfl⟩

lemma swap_ne_one : (Equiv.swap (0 : Fin 2) 1) ≠ 1 := by decide

/-- Frenkel's relative position `w` through the library's `relativePosition`: `y` lies in the
`B`-orbit of `(w⁻¹w₀)˙ B`. -/
theorem isInRelativePosition_iff_orbit {G W : Type*} [Group G] [Group W] (B : Subgroup G)
    (lift : W → G) (w₀ w : W) (y : G ⧸ B) :
    IsInRelativePosition B lift w₀ w y ↔ ∃ b ∈ B, ((b * lift (w⁻¹ * w₀) : G) : G ⧸ B) = y := by
  obtain ⟨h, hh⟩ := QuotientGroup.mk_out_eq_mul B (1 : G)
  rw [one_mul] at hh
  rw [IsInRelativePosition, relativePosition, DoubleCoset.eq]
  constructor
  · rintro ⟨b₁, hb₁, b₂, hb₂, he⟩
    refine ⟨Quotient.out ((1 : G) : G ⧸ B) * b₁⁻¹, mul_mem (by rw [hh]; exact h.2) (inv_mem hb₁),
      ?_⟩
    rw [he]
    conv_rhs => rw [← QuotientGroup.out_eq' y]
    have : Quotient.out ((1 : G) : G ⧸ B) * b₁⁻¹ *
        (b₁ * ((Quotient.out ((1 : G) : G ⧸ B))⁻¹ * Quotient.out y) * b₂) =
        Quotient.out y * b₂ := by group
    rw [this, QuotientGroup.mk_mul_of_mem _ hb₂]
  · rintro ⟨b, hb, rfl⟩
    obtain ⟨k, hk⟩ := QuotientGroup.mk_out_eq_mul B (b * lift (w⁻¹ * w₀))
    refine ⟨b⁻¹ * Quotient.out ((1 : G) : G ⧸ B), mul_mem (inv_mem hb) (by rw [hh]; exact h.2),
      k⁻¹, inv_mem k.2, ?_⟩
    rw [hk]
    group

/-- The stratum `w = w₀` contains the base flag `b' = b` (Frenkel's `B ẇ⁻¹ẇ₀ B`). -/
theorem stratum_w0_base :
    ((1 : ℚ), (baseFlag ℚ, resLine (1 : ℚ))) ∈
      nilpotentMiuraOperStratum resLine (borel ℚ) (upperTri ℚ) (strictUpper ℚ) (lift ℚ)
        (Equiv.swap 0 1) (Equiv.swap 0 1) := by
  refine ⟨⟨⟨by simp [strictUpper, resLine], 1, rfl, by simp [upperTri, resLine]⟩, rfl⟩,
    (isInRelativePosition_iff_orbit _ _ _ _ _).2 ⟨1, one_mem _, ?_⟩⟩
  simp [lift, baseFlag]

/-- The base flag is not in the generic stratum `w = 1` (`B ẇ₀ B ∌ 1`). -/
theorem base_not_generic :
    ((1 : ℚ), (baseFlag ℚ, resLine (1 : ℚ))) ∉
      nilpotentMiuraOperStratum resLine (borel ℚ) (upperTri ℚ) (strictUpper ℚ) (lift ℚ)
        (Equiv.swap 0 1) 1 := by
  rintro ⟨-, hw'⟩
  obtain ⟨b, hb, h⟩ := (isInRelativePosition_iff_orbit _ _ _ _ _).1 hw'
  dsimp only at h
  rw [baseFlag, QuotientGroup.eq, mul_one, inv_mem_iff] at h
  have hw := mul_mem (inv_mem hb) h
  rw [inv_mul_cancel_left, inv_one, one_mul, lift, if_neg swap_ne_one, mem_borel,
    ofConjAct_toConjAct] at hw
  simp [w0Unit] at hw

/-- Over residue `0`, the opposite flag `ẇ₀B` is in the generic stratum `w = 1`. -/
theorem generic_stratum_zero :
    ((0 : ℚ), (oppFlag, resLine (0 : ℚ))) ∈
      nilpotentMiuraOperStratum resLine (borel ℚ) (upperTri ℚ) (strictUpper ℚ) (lift ℚ)
        (Equiv.swap 0 1) 1 :=
  ⟨⟨by rw [resLine_zero]; exact zero_mem _, rfl⟩,
    (isInRelativePosition_iff_orbit _ _ _ _ _).2 ⟨1, one_mem _, by simp [lift, oppFlag]⟩⟩

open Polynomial

/-- The elementary modification `X · : ℚ[X] ↪ ℚ[X]` at `x = 0` is bounded by `λ₁ = 1`. -/
theorem mulX_bounded_one :
    LinearMap.IsCokernelAnnihilatedBy (LinearMap.mulLeft ℚ[X] (X : ℚ[X]))
      (Ideal.span {(X : ℚ[X])}) 1 := by
  intro y hy
  rw [pow_one, Ideal.smul_eq_mul, Ideal.mul_top, Ideal.mem_span_singleton'] at hy
  obtain ⟨a, rfl⟩ := hy
  exact ⟨a, by rw [LinearMap.mulLeft_apply, mul_comm]⟩

/-- `X · : ℚ[X] ↪ ℚ[X]` is not bounded by `0` (it is not an isomorphism). -/
theorem mulX_not_bounded_zero :
    ¬ LinearMap.IsCokernelAnnihilatedBy (LinearMap.mulLeft ℚ[X] (X : ℚ[X]))
      (Ideal.span {(X : ℚ[X])}) 0 := by
  intro h
  have hmem : (1 : ℚ[X]) ∈ Ideal.span {(X : ℚ[X])} ^ 0 • (⊤ : Submodule ℚ[X] ℚ[X]) := by
    rw [pow_zero, Ideal.smul_eq_mul, one_mul]; exact Submodule.mem_top
  obtain ⟨z, hz⟩ := (show Ideal.span {(X : ℚ[X])} ^ 0 • (⊤ : Submodule ℚ[X] ℚ[X]) ≤
    LinearMap.range (LinearMap.mulLeft ℚ[X] (X : ℚ[X])) from h) hmem
  rw [LinearMap.mulLeft_apply] at hz
  exact Polynomial.not_isUnit_X (IsUnit.of_mul_eq_one z hz)

/-- The trivial modification `id : ℚ[X] → ℚ[X]` (`λ = 0`) is bounded by every `c`, e.g. `1`. -/
theorem id_bounded_one :
    LinearMap.IsCokernelAnnihilatedBy (LinearMap.id : ℚ[X] →ₗ[ℚ[X]] ℚ[X])
      (Ideal.span {(X : ℚ[X])}) 1 :=
  fun y _ ↦ ⟨y, rfl⟩

section Hecke

open CategoryTheory AlgebraicGeometry Laumon

universe w

/-- A morphism of `𝒪`-modules on the sections over `V`, as a `Γ(V)`-linear map. -/
noncomputable def sectionMap {Y : Scheme.{w}} {M N : Y.Modules} (φ : M ⟶ N) (V : Y.Opens) :
    Γ(M, V) →ₗ[Γ(Y, V)] Γ(N, V) :=
  { toFun := φ.app V, map_add' := map_add _, map_smul' := Scheme.Modules.Hom.app_smul φ }

lemma sectionMap_surjective {Y : Scheme.{w}} {M N : Y.Modules} (e : M ≅ N) (V : Y.Opens) :
    Function.Surjective (sectionMap e.hom V) := fun s ↦
  ⟨sectionMap e.inv V s, by
    change (e.inv ≫ e.hom).app V s = s
    rw [e.inv_hom_id]
    rfl⟩

/-- A bound on a cokernel passes along a commutative square whose target side is onto. -/
lemma isCokernelAnnihilatedBy_of_comp_eq {A E₁ E₁' E₂ E₂' : Type*} [CommRing A]
    [AddCommGroup E₁] [Module A E₁] [AddCommGroup E₁'] [Module A E₁'] [AddCommGroup E₂]
    [Module A E₂] [AddCommGroup E₂'] [Module A E₂'] {β₁ : E₁ →ₗ[A] E₁'} {β₂ : E₂ →ₗ[A] E₂'}
    {f : E₁ →ₗ[A] E₂} {g : E₁' →ₗ[A] E₂'} (hg : Function.Surjective g)
    (h : g ∘ₗ β₁ = β₂ ∘ₗ f) {I : Ideal A} {c : ℕ} (h₁ : β₁.IsCokernelAnnihilatedBy I c) :
    β₂.IsCokernelAnnihilatedBy I c :=
  calc I ^ c • (⊤ : Submodule A E₂') = (I ^ c • ⊤ : Submodule A E₁').map g := by
        rw [Submodule.map_smul'', Submodule.map_top, LinearMap.range_eq_top.mpr hg]
    _ ≤ (LinearMap.range β₁).map g := Submodule.map_mono h₁
    _ = LinearMap.range (β₂ ∘ₗ f) := by rw [← h, LinearMap.range_comp]
    _ ≤ LinearMap.range β₂ := LinearMap.range_comp_le_range _ _

variable {X S : Scheme.{w}} {p : X ⟶ S} {T : Over S} {n d : ℕ}

/-- The bound of type `≤ λ` at `x` is a substack of `Mod^d_n`: it is closed under isomorphisms
of lower modifications. -/
theorem isBoundedAt_isClosedUnderIsomorphisms (x : T ⟶ Over.mk p) (lam : Fin n → ℕ) :
    (LowerModification.IsBoundedAt (d := d) x lam).IsClosedUnderIsomorphisms where
  of_iso {m m'} e hm V hV i := by
    refine isCokernelAnnihilatedBy_of_comp_eq
      (f := exteriorPower.map _ (sectionMap (HeckeLaumon.Hom.sub e.hom).hom V))
      (exteriorPower.map_surjective (sectionMap_surjective (HeckeLaumon.Hom.sheaf e.hom) V))
      ?_ (hm V hV i)
    rw [← exteriorPower.map_comp, ← exteriorPower.map_comp]
    congr 1
    exact LinearMap.ext fun s ↦ congrArg (fun ψ ↦ ψ.app V s) (HeckeLaumon.Hom.emb_comm e.hom)

/-- The bound is monotone in the partial sums `λ₁ + ⋯ + λ_i`: a modification of type `≤ λ` is of
type `≤ λ'` when every partial sum of `λ` is at most that of `λ'`. -/
theorem isBoundedAt_mono (x : T ⟶ Over.mk p) {lam lam' : Fin n → ℕ}
    (h : ∀ i, ∑ j ∈ Finset.Iic i, lam j ≤ ∑ j ∈ Finset.Iic i, lam' j)
    (m : LowerModification p T n d) (hm : LowerModification.IsBoundedAt x lam m) :
    LowerModification.IsBoundedAt x lam' m :=
  fun V hV i ↦ le_trans (Submodule.smul_mono_left (Ideal.pow_le_pow_right (h i))) (hm V hV i)

variable (ω : X.CharacterLineBundles ℤ) {m : ℕ} (μ : Fin (m + 1) → Fin n → ℤ)
  (hμ : ∀ j i, 0 ≤ Drinfeld.partialWeight (-μ) j i) (x : Fin (m + 1) → (T ⟶ Over.mk p))
  (lam : Fin n → ℕ) (hlam : Antitone lam)

/-- `q = h^←`: a point of `Z^{λ,μ,x}` identifies the bundle of its `Q`-point with the smaller
sheaf `E` of its modification `E ↪ E'`. -/
theorem multiPointHeckeZ_iso_sub (z : MultiPointHeckeZ p T ω μ hμ x lam hlam) :
    Nonempty (z.left.obj.toPluckerData.dual ≅ z.right.obj.sub) :=
  ⟨(ObjectProperty.ι _).mapIso (CoreHom.iso z.hom)⟩

/-- The `std` bound: for a point of `Z^{λ,μ,x}`, `I_x^{max λ}` kills the cokernel of `E ↪ E'` on
every affine, for `I_x` the ideal of the graph of `x = x 0`. -/
theorem multiPointHeckeZ_std_bound (z : MultiPointHeckeZ p T ω μ hμ x lam hlam) (hn : 0 < n)
    (V : (family p T).Opens) (hV : IsAffineOpen V) :
    LinearMap.IsCokernelAnnihilatedBy (sectionMap z.right.obj.emb V)
      (RingHom.ker ((Drinfeld.graph p T (x 0)).app V).hom) (Finset.univ.sup lam) := by
  have hs : ∑ j ∈ Finset.Iic (⟨0, hn⟩ : Fin n), lam j = lam ⟨0, hn⟩ :=
    Finset.sum_eq_single_of_mem _ (Finset.mem_Iic.2 le_rfl) fun j hj hne ↦
      absurd (Fin.ext (Nat.le_zero.1 (Fin.le_iff_val_le_val.1
        (Finset.mem_Iic.1 hj : j ≤ ⟨0, hn⟩)))) hne
  have h₁ := z.right.property V hV ⟨0, hn⟩
  rw [hs] at h₁
  refine le_trans (Submodule.smul_mono_left (Ideal.pow_le_pow_right
    (Finset.le_sup (f := lam) (Finset.mem_univ ⟨0, hn⟩)))) ?_
  exact isCokernelAnnihilatedBy_of_comp_eq (exteriorPower.oneEquiv _ _).surjective
    (exteriorPower.oneEquiv_naturality _) h₁

/-- The `det` bound and the length: for a point of `Z^{λ,μ,x}`, `E'/E` has length `|λ|`, and
`I_x^{|λ|}` kills the cokernel of `Λ^n E ↪ Λ^n E'` on every affine. -/
theorem multiPointHeckeZ_det_bound (z : MultiPointHeckeZ p T ω μ hμ x lam hlam) (hn : 0 < n) :
    IsTorsionFamily p T (fun _ ↦ ∑ i, lam i) (Limits.cokernel z.right.obj.emb) ∧
      ∀ V : (family p T).Opens, IsAffineOpen V →
        LinearMap.IsCokernelAnnihilatedBy (exteriorPower.map n (sectionMap z.right.obj.emb V))
          (RingHom.ker ((Drinfeld.graph p T (x 0)).app V).hom) (∑ i, lam i) := by
  refine ⟨z.right.obj.quot, fun V hV ↦ ?_⟩
  obtain ⟨k, rfl⟩ : ∃ k, n = k + 1 := ⟨n - 1, by omega⟩
  have h₁ := z.right.property V hV (Fin.last k)
  rwa [show Finset.Iic (Fin.last k) = Finset.univ from
    Finset.eq_univ_of_forall fun j ↦ Finset.mem_Iic.2 (Fin.le_last j)] at h₁

/-- The `Q`-leg is the open `Q^{-μ,x}`: for a point of `Z^{λ,μ,x}`, near every point of `X_T` the
top form `κ_n^*` maps onto `I_D · L_n`, `I_D = ∏_j I_{x_j}^{c^j_n}` (`s_n` a maximal embedding). -/
theorem multiPointHeckeZ_isMaximal_top (z : MultiPointHeckeZ p T ω μ hμ x lam hlam) (hn : 0 < n)
    (y : family p T) :
    ∃ U : (family p T).Opens, y ∈ U ∧ ∀ V ≤ U, IsAffineOpen V →
      Submodule.span Γ(family p T, V) (Set.range ((z.left.obj.kappa n hn le_rfl).app V)) =
        (∏ j, RingHom.ker ((Drinfeld.graph p T (x j)).app V).hom ^
          (Drinfeld.partialWeight (-μ) j n).toNat) • ⊤ :=
  z.left.property n hn le_rfl y

/-- With `μ = 0` the `Q`-point of a point of `Z^{λ,0,x}` lies in `Q^0` (`IsDegreeZero`: `κ_n^*` is
onto near every point), the `Q`-leg of `Laumon.HeckeZ`: the case `m = 0`, `μ = 0` is `Z^{λ,x}`. -/
theorem multiPointHeckeZ_zero_isDegreeZero (hμ₀ : ∀ j i, 0 ≤ Drinfeld.partialWeight
    (-(0 : Fin (m + 1) → Fin n → ℤ)) j i) (z : MultiPointHeckeZ p T ω 0 hμ₀ x lam hlam)
    (hn : 0 < n) :
    Drinfeld.PluckerData.IsDegreeZero _ hn z.left.obj.toPluckerData := by
  intro y
  obtain ⟨U, hy, hU⟩ := z.left.property n hn le_rfl y
  refine ⟨U, hy, fun V hV hVa ↦ ?_⟩
  rw [hU V hV hVa]
  simp only [neg_zero, Drinfeld.partialWeight, Pi.zero_apply, Finset.sum_const_zero,
    Int.toNat_zero, pow_zero, Finset.prod_const_one, one_smul]

end Hecke

end NilpotentMiuraSanity
