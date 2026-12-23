import Canon.Lemmas.ComplementaryLemmas.Wirtinger
import Canon.RepresentationTheory.GeometricLanglands.NonabelianHodge.HermitianMetric
import Mathlib.Algebra.MvPolynomial.PDeriv
import Mathlib.Analysis.Complex.Basic
import Mathlib.Combinatorics.Nullstellensatz

noncomputable section

namespace ComplementaryLemmas.HolomorphicCoordinates

open Sum Wirtinger

/-- The value of a sum of derivations. -/
theorem sum_apply {κ A : Type*} [CommRing A] [Algebra ℂ A] (s : Finset κ)
    (D : κ → Derivation ℂ A A) (f : A) : (∑ a ∈ s, D a) f = ∑ a ∈ s, D a f :=
  map_sum ((Pi.evalAddMonoidHom _ f).comp
    (Derivation.coeFnAddMonoidHom (R := ℂ) (A := A) (M := A))) _ _

section

variable {ι A : Type*} [CommRing A] [StarRing A] [Algebra ℂ A] [StarModule ℂ A]
  (c : HolomorphicCoordinates ι A)

/-- The functions `zᵢ` (at `inl i`) and `z̄ᵢ` (at `inr i`). -/
def coordinate : ι ⊕ ι → A := Sum.elim c.coord fun i => star (c.coord i)

/-- The coordinate fields are dual to the functions `zᵢ`, `z̄ᵢ`. -/
theorem apply_coordinate [DecidableEq ι] (a b : ι ⊕ ι) :
    c.toFun a (coordinate c b) = if a = b then 1 else 0 := by
  have h (i j : ι) : c.toFun (inl i) (c.coord j) = if i = j then 1 else 0 := by
    split_ifs with hij
    · rw [hij, c.apply_coord_self]
    · exact c.apply_coord_of_ne i j hij
  rcases a with i | i <;> rcases b with j | j
  · simpa [coordinate] using h i j
  · have := c.star_apply (inr i) (c.coord j)
    rw [c.antiholo_coord, star_zero] at this
    simpa [coordinate] using this
  · simpa [coordinate] using c.antiholo_coord i j
  · have := c.star_apply (inl i) (c.coord j)
    rw [h, apply_ite star, star_one, star_zero] at this
    simpa [coordinate] using this

/-- Every derivation is a combination of the coordinate fields,
`D = Σ D(zᵢ) ∂/∂zᵢ + Σ D(z̄ᵢ) ∂/∂z̄ᵢ`. -/
theorem sum_smul_field [Fintype ι] (D : Derivation ℂ A A) :
    ∑ a, D (coordinate c a) • c.toFun a = D := by
  classical
  have key (b : ι ⊕ ι) : (∑ a, D (coordinate c a) • c.toFun a) (coordinate c b) =
      D (coordinate c b) := by
    simp [sum_apply, apply_coordinate, -Fintype.sum_sum_type]
  refine sub_eq_zero.1 (c.eq_zero_of_coord _ (fun i => ?_) fun i => ?_)
  · exact sub_eq_zero.2 (key (inl i))
  · exact sub_eq_zero.2 (key (inr i))

/-- The coordinate fields are linearly independent. -/
theorem linearIndependent_field : LinearIndependent A c.toFun := by
  classical
  refine linearIndependent_iff'.2 fun s g hg b hb => ?_
  have := DFunLike.congr_fun hg (coordinate c b)
  simpa [sum_apply, apply_coordinate, hb] using this

end

/-- A point has no coordinates: the smooth functions on it are `ℂ`, without derivations. -/
theorem isEmpty_of_point {ι : Type*} (c : HolomorphicCoordinates ι ℂ) : IsEmpty ι :=
  ⟨fun i => one_ne_zero (α := ℂ) ((c.apply_coord_self i).symm.trans
    ((c.toFun (inl i)).map_algebraMap (c.coord i)))⟩

/-- The coordinates `z₁, …, zₙ` on an open set `U` of `ℂ^n`, with the smooth functions on `U`. -/
def openSet {n : ℕ} (U : TopologicalSpace.Opens (EuclideanSpace ℝ (Fin (n + n)))) :
    HolomorphicCoordinates (Fin n) (smoothStar U) where
  toFun := field
  star_apply := field_swap_star
  commute := field_comm
  coord i := complexCoordinate (inl i)
  apply_coord_self i := (field_complexCoordinate _ _).trans (if_pos rfl)
  apply_coord_of_ne i j h := (field_complexCoordinate _ _).trans (if_neg (by simpa using h))
  antiholo_coord i j := (field_complexCoordinate _ _).trans (if_neg (by simp))
  eq_zero_of_coord D h h' := derivation_eq_zero_of_complexCoordinate fun a => by
    rcases a with i | i
    · exact h i
    · have hx (j) : star (realCoordinate j : smoothStar U) = realCoordinate j :=
        Subtype.ext (funext fun x => Complex.conj_ofReal _)
      have := h' i
      simpa [complexCoordinate, star_smul, hx, sub_eq_add_neg] using this
  ext_of_coord _ _ h := starAlgHom_ext h

end ComplementaryLemmas.HolomorphicCoordinates

namespace ComplementaryLemmas.HermitianMetric

open MvPolynomial ComplexOrder

/-- `ℂ[x, y]` (`x = X 0`, `y = X 1`), polynomial functions on `ℂ = ℝ²`. -/
abbrev PolyFun := MvPolynomial (Fin 2) ℂ

/-- Complex conjugation of polynomial functions (`x`, `y` real, coefficients conjugated). -/
instance : StarRing PolyFun where
  star := map (starRingEnd ℂ)
  star_involutive f := by
    change map _ (map _ f) = f
    rw [MvPolynomial.map_map]
    convert map_id f
    exact RingHom.ext fun z => by simp
  star_mul f g := by
    change map _ (f * g) = map _ g * map _ f
    rw [map_mul, mul_comm]
  star_add f g := map_add _ f g

theorem star_eq (f : PolyFun) : star f = map (starRingEnd ℂ) f := rfl

theorem star_smul' (c : ℂ) (f : PolyFun) : star (c • f) = (starRingEnd ℂ c) • star f := by
  simp [star_eq, smul_eq_C_mul]

instance : StarModule ℂ PolyFun := ⟨star_smul'⟩

theorem star_pderiv (i : Fin 2) (f : PolyFun) : star (pderiv i f) = pderiv i (star f) := by
  simp [star_eq, pderiv_map]

/-- Evaluation at a real point commutes with conjugation. -/
theorem eval_star (r : Fin 2 → ℝ) (f : PolyFun) :
    eval (fun i => (r i : ℂ)) (star f) = starRingEnd ℂ (eval (fun i => (r i : ℂ)) f) := by
  rw [star_eq]
  induction f using MvPolynomial.induction_on with
  | C a => simp
  | add p q hp hq => simp [hp, hq]
  | mul_X p i hp => simp [hp]

/-- The cone of sums of Hermitian squares `Σ s̄ s`. -/
def hsq : AddSubmonoid PolyFun := AddSubmonoid.closure (Set.range fun s => star s * s)

theorem eval_nonneg_of_mem_hsq (r : Fin 2 → ℝ) {p : PolyFun} (hp : p ∈ hsq) :
    0 ≤ eval (fun i => (r i : ℂ)) p := by
  induction hp using AddSubmonoid.closure_induction with
  | mem x hx =>
    obtain ⟨s, rfl⟩ := hx
    rw [eval_mul, eval_star]
    exact star_mul_self_nonneg _
  | zero => simp
  | add x y _ _ hx hy => rw [eval_add]; exact add_nonneg hx hy

/-- A polynomial function vanishing at every real point (already on `ℕ²`) is zero. -/
theorem eq_zero_of_eval_real (p : PolyFun) (h : ∀ r : Fin 2 → ℝ, eval (fun i => (r i : ℂ)) p = 0) :
    p = 0 := by
  refine eq_zero_of_eval_zero_at_prod_finset p
    (fun i => (Finset.range (p.degreeOf i + 1)).image (Nat.cast : ℕ → ℂ)) (fun i => ?_) ?_
  · rw [Finset.card_image_of_injective _ Nat.cast_injective, Finset.card_range]
    exact Nat.lt_succ_self _
  · intro x hx
    simp only [Finset.mem_image] at hx
    choose n _ hn using hx
    have hx' : x = fun i => ((n i : ℝ) : ℂ) := funext fun i => by simp [hn]
    rw [hx']
    exact h _

theorem eq_zero_of_mem_hsq {p : PolyFun} (hp : p ∈ hsq) (hn : -p ∈ hsq) : p = 0 :=
  eq_zero_of_eval_real p fun r => le_antisymm
    (neg_nonneg.mp (by simpa using eval_nonneg_of_mem_hsq r hn)) (eval_nonneg_of_mem_hsq r hp)

/-- `f ≤ g` iff `g - f` is a sum of Hermitian squares. -/
instance : PartialOrder PolyFun where
  le f g := g - f ∈ hsq
  le_refl f := by
    rw [sub_self]
    exact zero_mem _
  le_trans f g h hfg hgh := by
    rw [← sub_add_sub_cancel h g f]
    exact add_mem hgh hfg
  le_antisymm f g hfg hgf := by
    have := eq_zero_of_mem_hsq (p := g - f) hfg (by rw [neg_sub]; exact hgf)
    exact (sub_eq_zero.mp this).symm

instance : StarOrderedRing PolyFun where
  le_iff x y := by
    refine ⟨fun h => ⟨y - x, h, by abel⟩, ?_⟩
    rintro ⟨p, hp, rfl⟩
    change x + p - x ∈ hsq
    rw [add_sub_cancel_left]
    exact hp

/-- `∂/∂z = (∂/∂x - i ∂/∂y)/2`. -/
def dz : Derivation ℂ PolyFun PolyFun := (2⁻¹ : ℂ) • (pderiv 0 - Complex.I • pderiv 1)

/-- `∂/∂z̄ = (∂/∂x + i ∂/∂y)/2`. -/
def dzbar : Derivation ℂ PolyFun PolyFun := (2⁻¹ : ℂ) • (pderiv 0 + Complex.I • pderiv 1)

/-- The coordinate `z = x + iy`. -/
def zPoly : PolyFun := X 0 + Complex.I • X 1

theorem dzbar_zPoly : dzbar zPoly = 0 := by
  simp [dzbar, zPoly, pderiv_X, smul_smul, mul_assoc, Complex.I_mul_I]

theorem star_dz (f : PolyFun) : star (dz f) = dzbar (star f) := by
  simp [dz, dzbar, star_sub, star_pderiv]

theorem star_dzbar (f : PolyFun) : star (dzbar f) = dz (star f) := by
  simp [dz, dzbar, star_pderiv, sub_eq_add_neg]

theorem lie_dz_dzbar : ⁅dz, dzbar⁆ = 0 := by
  refine derivation_ext fun i => ?_
  rw [Derivation.commutator_apply]
  fin_cases i <;> simp [dz, dzbar, pderiv_X]

/-- `∂/∂z` at `inl`, `∂/∂z̄` at `inr`. -/
def coordFun : Fin 1 ⊕ Fin 1 → Derivation ℂ PolyFun PolyFun :=
  Sum.elim (fun _ => dz) (fun _ => dzbar)

theorem dz_zPoly : dz zPoly = 1 := by
  have h : pderiv 0 zPoly = 1 := by simp [zPoly, pderiv_X]
  have h' : pderiv 1 zPoly = Complex.I • (1 : PolyFun) := by simp [zPoly, pderiv_X]
  rw [dz, Derivation.smul_apply, Derivation.sub_apply, Derivation.smul_apply, h, h', smul_smul,
    Complex.I_mul_I, neg_one_smul, sub_neg_eq_add, ← two_smul ℂ, smul_smul,
    inv_mul_cancel₀ two_ne_zero, one_smul]

theorem star_X (i : Fin 2) : star (X i : PolyFun) = X i := map_X _ i

theorem star_zPoly : star zPoly = X 0 - Complex.I • X 1 := by
  rw [zPoly, star_add, star_smul', star_X, star_X, Complex.conj_I, neg_smul, sub_eq_add_neg]

/-- The holomorphic coordinate `z = x + iy` on `U = ℂ`, with the polynomial functions `ℂ[x, y]`. -/
def plane : HolomorphicCoordinates (Fin 1) PolyFun where
  toFun := coordFun
  star_apply a f := by
    rcases a with i | i
    · exact (star_dz f).symm
    · exact (star_dzbar f).symm
  commute a b := by
    rcases a with i | i <;> rcases b with j | j <;> fin_cases i <;> fin_cases j <;>
      simp [coordFun, lie_dz_dzbar]
    rw [← lie_skew, lie_dz_dzbar, neg_zero]
  coord _ := zPoly
  apply_coord_self _ := dz_zPoly
  apply_coord_of_ne i j h := absurd (Subsingleton.elim i j) h
  antiholo_coord _ _ := dzbar_zPoly
  eq_zero_of_coord D h h' := by
    have h₁ := h 0
    have h₂ := h' 0
    rw [zPoly, map_add, Derivation.map_smul] at h₁
    rw [star_zPoly, map_sub, Derivation.map_smul] at h₂
    have h₃ : D (X 0) = 0 := by
      have := congrArg₂ (· + ·) h₁ h₂
      simp only [add_add_sub_cancel, add_zero, ← two_smul ℂ (D _)] at this
      exact (smul_eq_zero.1 this).resolve_left two_ne_zero
    rw [h₃, zero_add] at h₁
    have h₄ : D (X 1) = 0 := (smul_eq_zero.1 h₁).resolve_left Complex.I_ne_zero
    exact derivation_ext fun i => by fin_cases i <;> simp [h₃, h₄]
  ext_of_coord φ ψ h := by
    have hre (χ : PolyFun →⋆ₐ[ℂ] ℂ) (i : Fin 2) : (χ (X i)).im = 0 := by
      have := map_star χ (X i)
      rw [star_X] at this
      exact Complex.conj_eq_iff_im.1 this.symm
    have h0 := h 0
    simp only [zPoly, map_add, map_smul, smul_eq_mul] at h0
    have hX (i : Fin 2) : φ (X i) = ψ (X i) := by
      have h₁ := congrArg Complex.re h0
      have h₂ := congrArg Complex.im h0
      simp only [Complex.add_re, Complex.add_im, Complex.I_mul_re, Complex.I_mul_im, hre] at h₁ h₂
      fin_cases i
      · exact Complex.ext (by simpa using h₁) (by simp [hre])
      · exact Complex.ext (by simpa using h₂) (by simp [hre])
    have hAlg : (φ : PolyFun →ₐ[ℂ] ℂ) = ψ := MvPolynomial.algHom_ext hX
    exact StarAlgHom.ext fun f => DFunLike.congr_fun hAlg f

/-- The connection `d + z dz` on the trivial line `M = A` over `ℂ`: `D_{∂z} = ∂/∂z + z`,
`D_{∂z̄} = ∂/∂z̄` (Simpson §1, p. 13: a connection in coordinates). -/
def zConn : CoordinateOperator PolyFun plane.toFun where
  toFun a := (plane.toFun a).toLinearMap +
    LinearMap.mulLeft ℂ (Sum.elim (fun _ => zPoly) (fun _ => 0) a)
  leibniz a f m := by
    simp only [LinearMap.add_apply, Derivation.coeFn_coe, LinearMap.mulLeft_apply,
      smul_eq_mul, Derivation.leibniz]
    ring

/-- `D'' = ∂̄ + z dz`, `θ = z` along `∂/∂z`, `∂̄` along `∂/∂z̄`. -/
def higgsOp : CoordinateOperator PolyFun plane.antiholo where
  toFun := Sum.elim (fun _ => LinearMap.mulLeft ℂ zPoly) (fun _ => dzbar.toLinearMap)
  leibniz a f m := by
    rcases a with i | i <;>
      simp [HolomorphicCoordinates.antiholo, plane, coordFun, Derivation.leibniz, smul_eq_mul] <;>
      ring

/-- The Higgs line bundle `(O, θ = z dz)` on `U = ℂ`, `D'' = ∂̄ + z dz`; `(D'')² = 0` since `z` is
holomorphic (Simpson §2, before Lemma 2.5: a Higgs bundle `(E, D'' = ∂̄ + θ)`). -/
def zHiggs : CoordinateHiggsBundle PolyFun plane where
  toCoordinateOperator := higgsOp
  isIntegrable a b := by
    have h : ∀ m, zPoly * dzbar m - dzbar (zPoly * m) = 0 := fun m => by
      rw [Derivation.leibniz, dzbar_zPoly, smul_zero, add_zero, smul_eq_mul, sub_self]
    rcases a with i | i <;> rcases b with j | j <;> obtain rfl := Subsingleton.elim i j <;>
      simp only [CoordinateOperator.curvature]
    · rw [Ring.lie_def, sub_self]
    · refine LinearMap.ext fun m => ?_
      simpa [higgsOp, Ring.lie_def] using h m
    · refine LinearMap.ext fun m => ?_
      simpa [higgsOp, Ring.lie_def, sub_eq_zero, eq_comm] using h m
    · rw [Ring.lie_def, sub_self]

/-- The flat Hermitian metric `(e, f) = e f̄` on the trivial line `M = A` over `ℂ` (Simpson §1,
p. 13: a metric `K : V ≅ V̄*`). -/
def flatK : Module.HermitianMetric PolyFun PolyFun where
  toFun := LinearMap.mk₂'ₛₗ (RingHom.id PolyFun) (starRingEnd PolyFun)
    (fun e f => e * star f) (fun _ _ _ => add_mul _ _ _)
    (fun _ _ _ => by simp [smul_eq_mul, mul_assoc])
    (fun _ _ _ => by simp [star_add, mul_add])
    (fun _ _ _ => by simp [smul_eq_mul, star_mul', starRingEnd_apply]; ring)
  star_apply e f := by simp [star_mul', mul_comm]
  nonneg e := by
    change e * star e - 0 ∈ hsq
    rw [sub_zero]
    exact AddSubmonoid.subset_closure ⟨star e, by simp⟩
  bijective_flip := by
    refine ⟨fun f f' h => ?_, fun φ => ⟨star (φ 1), LinearMap.ext_ring ?_⟩⟩
    · have h1 := LinearMap.congr_fun h 1
      simp only [LinearMap.flip_apply, LinearMap.mk₂'ₛₗ_apply, one_mul] at h1
      exact star_injective h1
    · simp

end ComplementaryLemmas.HermitianMetric

end
