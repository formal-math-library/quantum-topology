import Canon.Geometry.Manifold.VectorBundle.HarmonicBundle
import Canon.Geometry.Manifold.VectorBundle.HarmonicBundle.Sanity
import Mathlib.Data.Fin.VecNotation
import Mathlib.Tactic.FinCases
import Mathlib.Data.Complex.BigOperators
import Mathlib.Tactic.LinearCombination

open CategoryTheory

namespace RT.Witnesses.Geometry.Manifold.VectorBundle.HarmonicBundle

/-- The invariant forms `Λ(dz, dz̄)`, coordinates `(1, dz, dz̄, dz ∧ dz̄)`. -/
abbrev Forms := Fin 4 → ℂ

/-- The bidegree of each basis form. -/
def degOf : Fin 4 → ℕ × ℕ := ![(0, 0), (1, 0), (0, 1), (1, 1)]

/-- Forms of type `(p, q)`. -/
def bideg (i : ℕ × ℕ) : Submodule ℂ Forms where
  carrier := {x | ∀ k, degOf k ≠ i → x k = 0}
  add_mem' {x y} hx hy k hk := by simp [hx k hk, hy k hk]
  zero_mem' _ _ := rfl
  smul_mem' c x hx k hk := by simp [hx k hk]

/-- The operator scaling the coordinate `k` by `c (degOf k)`. -/
def diag (c : ℕ × ℕ → ℂ) : Module.End ℂ Forms where
  toFun x k := c (degOf k) * x k
  map_add' x y := by ext k; simp [mul_add]
  map_smul' a x := by ext k; simp; ring

/-- `dz ∧ -`. -/
def wedgeDz : Module.End ℂ Forms where
  toFun x := ![0, x 0, 0, x 2]
  map_add' x y := by ext k; fin_cases k <;> simp
  map_smul' a x := by ext k; fin_cases k <;> simp

/-- `dz̄ ∧ -`. -/
def wedgeDzBar : Module.End ℂ Forms where
  toFun x := ![0, 0, x 0, -x 1]
  map_add' x y := by ext k; fin_cases k <;> simp; ring
  map_smul' a x := by ext k; fin_cases k <;> simp

/-- The contraction adjoint to `dz ∧ -`. -/
def iotaDz : Module.End ℂ Forms where
  toFun x := ![x 1, 0, x 3, 0]
  map_add' x y := by ext k; fin_cases k <;> simp
  map_smul' a x := by ext k; fin_cases k <;> simp

/-- The contraction adjoint to `dz̄ ∧ -`. -/
def iotaDzBar : Module.End ℂ Forms where
  toFun x := ![x 2, -x 3, 0, 0]
  map_add' x y := by ext k; fin_cases k <;> simp; ring
  map_smul' a x := by ext k; fin_cases k <;> simp

/-- `Λ`, the adjoint of `L = i dz ∧ dz̄ ∧ -`. -/
def lefschetzAdj : Module.End ℂ Forms where
  toFun x := ![-Complex.I * x 3, 0, 0, 0]
  map_add' x y := by ext k; fin_cases k <;> simp; ring
  map_smul' a x := by ext k; fin_cases k <;> simp; ring

/-- The pointwise `L²` product (the basis is orthonormal). -/
def l2 : Forms →ₗ[ℂ] Forms →ₛₗ[starRingEnd ℂ] ℂ :=
  LinearMap.mk₂'ₛₗ (RingHom.id ℂ) (starRingEnd ℂ) (fun x y => ∑ k, x k * starRingEnd ℂ (y k))
    (fun x x' y => by simp [add_mul, Finset.sum_add_distrib])
    (fun c x y => by simp [Finset.mul_sum, mul_assoc])
    (fun x y y' => by simp [mul_add, Finset.sum_add_distrib])
    (fun c x y => by simp [Finset.mul_sum]; exact Finset.sum_congr rfl fun _ _ => by ring)

theorem l2_apply (x y : Forms) : l2 x y = ∑ k, x k * starRingEnd ℂ (y k) := rfl

/-- The wedge product `x ∧ y` of invariant forms. -/
def wedge (x y : Forms) : Forms :=
  ![x 0 * y 0, x 0 * y 1 + x 1 * y 0, x 0 * y 2 + x 2 * y 0,
    x 0 * y 3 + x 3 * y 0 + x 1 * y 2 - x 2 * y 1]

/-- The unit form `1`. -/
def one : Forms := ![1, 0, 0, 0]

theorem mul_eq_zero_of_degOf {x y : Forms} {i j : ℕ × ℕ} (hx : x ∈ bideg i) (hy : y ∈ bideg j)
    {m n k : Fin 4} (hmn : degOf m + degOf n = degOf k) (hk : degOf k ≠ i + j) :
    x m * y n = 0 := by
  by_cases hm : degOf m = i
  · by_cases hn : degOf n = j
    · exact absurd (by rw [← hmn, hm, hn]) hk
    · rw [hy n hn, mul_zero]
  · rw [hx m hm, zero_mul]

theorem wedge_mem {x y : Forms} {i j : ℕ × ℕ} (hx : x ∈ bideg i) (hy : y ∈ bideg j) :
    wedge x y ∈ bideg (i + j) := by
  intro k hk
  have z := fun m n (h : degOf m + degOf n = degOf k) => mul_eq_zero_of_degOf hx hy h hk
  fin_cases k
  · exact (z 0 0 rfl :)
  · show x 0 * y 1 + x 1 * y 0 = 0
    rw [z 0 1 rfl, z 1 0 rfl, add_zero]
  · show x 0 * y 2 + x 2 * y 0 = 0
    rw [z 0 2 rfl, z 2 0 rfl, add_zero]
  · show x 0 * y 3 + x 3 * y 0 + x 1 * y 2 - x 2 * y 1 = 0
    rw [z 0 3 rfl, z 3 0 rfl, z 1 2 rfl, z 2 1 rfl]; ring

theorem single_mem (k : Fin 4) (c : ℂ) : Pi.single k c ∈ bideg (degOf k) := fun j hj => by
  have : j ≠ k := fun h => hj (h ▸ rfl)
  simp [this]

theorem diag_of_mem {c : ℕ × ℕ → ℂ} {i : ℕ × ℕ} {x : Forms} (hx : x ∈ bideg i) :
    diag c x = c i • x := by
  ext k
  show c (degOf k) * x k = c i * x k
  by_cases hk : degOf k = i
  · rw [hk]
  · rw [hx k hk, mul_zero, mul_zero]

theorem bideg_isInternal : DirectSum.IsInternal bideg := by
  refine DirectSum.isInternal_submodule_of_iSupIndep_of_iSup_eq_top ?_ ?_
  · refine iSupIndep_def.2 fun i => Submodule.disjoint_def.2 fun x hx hx' => ?_
    let P := diag fun d => if d = i then 1 else 0
    have hP : ⨆ (j) (_ : j ≠ i), bideg j ≤ LinearMap.ker P := iSup₂_le fun j hj y hy => by
      refine LinearMap.mem_ker.2 (funext fun k => ?_)
      show (if degOf k = i then (1 : ℂ) else 0) * y k = 0
      split_ifs with hk
      · rw [hy k (hk ▸ fun h => hj h.symm), mul_zero]
      · rw [zero_mul]
    have h1 : P x = x := by rw [diag_of_mem hx, if_pos rfl, one_smul]
    rw [← h1]
    exact LinearMap.mem_ker.1 (hP hx')
  · refine eq_top_iff.2 fun x _ => ?_
    rw [← Finset.univ_sum_single x]
    exact Submodule.sum_mem _ fun k _ => Submodule.mem_iSup_of_mem (degOf k) (single_mem k _)

theorem l2_self_pos (x : Forms) (hx : x ≠ 0) : 0 < (l2 x x).re := by
  obtain ⟨k, hk⟩ := Function.ne_iff.1 hx
  simp only [l2_apply, Complex.mul_conj, Complex.re_sum, Complex.ofReal_re]
  exact Finset.sum_pos' (fun j _ => Complex.normSq_nonneg _)
    ⟨k, Finset.mem_univ _, Complex.normSq_pos.2 hk⟩

/-- The invariant forms of `Hom(L_a, L_{a + b})`, Higgs field `b dz`. -/
noncomputable def invariantForms (b : ℂ) : HarmonicBundle.FormComplex Forms where
  type := bideg
  isInternal := bideg_isInternal
  del := 0
  delBar := 0
  theta := b • wedgeDz
  thetaBar := starRingEnd ℂ b • wedgeDzBar
  del_mem _ := Submodule.zero_mem _
  delBar_mem _ := Submodule.zero_mem _
  theta_mem {p q x} hx k hk := by
    fin_cases k <;> simp [wedgeDz] <;> refine Or.inr (hx _ ?_) <;>
      simp_all [degOf, Prod.ext_iff]
    omega
  thetaBar_mem {p q x} hx k hk := by
    fin_cases k <;> simp [wedgeDzBar] <;> refine Or.inr (hx _ ?_) <;>
      simp_all [degOf, Prod.ext_iff] <;> omega
  del_sq := by simp
  delBar_sq := by simp
  theta_sq := by
    refine LinearMap.ext fun x => funext fun k => ?_
    fin_cases k <;> simp [wedgeDz]
  thetaBar_sq := by
    refine LinearMap.ext fun x => funext fun k => ?_
    fin_cases k <;> simp [wedgeDzBar]
  del_theta := by simp
  delBar_thetaBar := by simp
  del_thetaBar := by simp
  delBar_theta := by simp
  curvature := by
    refine LinearMap.ext fun x => funext fun k => ?_
    fin_cases k <;> simp [wedgeDz, wedgeDzBar]; ring
  inner := l2
  inner_conj x y := by simp [l2_apply, mul_comm]
  inner_self_pos := l2_self_pos
  type_orthogonal i j hij x hx y hy := by
    rw [l2_apply]
    refine Finset.sum_eq_zero fun k _ => ?_
    by_cases hk : degOf k = i
    · rw [hy k (hk ▸ hij), map_zero, mul_zero]
    · rw [hx k hk, zero_mul]
  delStar := 0
  delBarStar := 0
  thetaStar := starRingEnd ℂ b • iotaDz
  thetaBarStar := b • iotaDzBar
  del_adjoint x y := by simp
  delBar_adjoint x y := by simp
  theta_adjoint x y := by
    simp [l2_apply, Fin.sum_univ_four, wedgeDz, iotaDz]; ring
  thetaBar_adjoint x y := by
    simp [l2_apply, Fin.sum_univ_four, wedgeDzBar, iotaDzBar]; ring
  lambda := lefschetzAdj
  delStar_eq := by simp
  delBarStar_eq := by simp
  thetaStar_eq := by
    refine LinearMap.ext fun x => funext fun k => ?_
    fin_cases k <;> simp [wedgeDzBar, iotaDz, lefschetzAdj] <;> ring_nf <;>
      simp [Complex.I_sq]
  thetaBarStar_eq := by
    refine LinearMap.ext fun x => funext fun k => ?_
    fin_cases k <;> simp [wedgeDz, iotaDzBar, lefschetzAdj] <;> ring_nf <;>
      simp [Complex.I_sq]

theorem invariantForms_d_apply (b : ℂ) (x : Forms) : (invariantForms b).d x =
    ![0, b * x 0, starRingEnd ℂ b * x 0, b * x 2 - starRingEnd ℂ b * x 1] := by
  funext k
  fin_cases k <;> simp [HarmonicBundle.FormComplex.d, HarmonicBundle.FormComplex.dPrime,
    HarmonicBundle.FormComplex.dDoublePrime, invariantForms, wedgeDz, wedgeDzBar]
  ring

theorem invariantForms_dStar_apply (b : ℂ) (x : Forms) : (invariantForms b).dStar x =
    ![b * x 2 + starRingEnd ℂ b * x 1, -(b * x 3), starRingEnd ℂ b * x 3, 0] := by
  funext k
  fin_cases k <;> simp [HarmonicBundle.FormComplex.dStar, HarmonicBundle.FormComplex.dPrimeStar,
    HarmonicBundle.FormComplex.dDoublePrimeStar, invariantForms, iotaDz, iotaDzBar]

theorem invariantForms_typeScale (b : ℂ) (c : ℕ × ℕ → ℂ) :
    (invariantForms b).typeScale c = diag c :=
  (invariantForms b).ext_of_type fun _ _ _ hx => by
    rw [(invariantForms b).typeScale_of_mem c hx, diag_of_mem hx]

/-- With Higgs field `b dz`, `b ≠ 0`, no nonzero invariant form is harmonic. -/
theorem eq_zero_of_mem_harmonicForms {b : ℂ} (hb : b ≠ 0) {x : Forms}
    (hx : x ∈ (invariantForms b).harmonicForms) : x = 0 := by
  obtain ⟨h1, h2⟩ := Submodule.mem_inf.1 hx
  rw [LinearMap.mem_ker, invariantForms_d_apply] at h1
  rw [LinearMap.mem_ker, invariantForms_dStar_apply] at h2
  have hb' : starRingEnd ℂ b ≠ 0 := by simpa using hb
  have e1 : b * x 0 = 0 := by simpa using congrFun h1 1
  have e2 : b * x 2 - starRingEnd ℂ b * x 1 = 0 := by simpa using congrFun h1 3
  have e3 : b * x 2 + starRingEnd ℂ b * x 1 = 0 := by simpa using congrFun h2 0
  have e4 : b * x 3 = 0 := by simpa using congrFun h2 1
  have e5 : b * x 2 = 0 := by linear_combination (e2 + e3) / 2
  have e6 : starRingEnd ℂ b * x 1 = 0 := by linear_combination (e3 - e2) / 2
  funext k
  fin_cases k
  · exact (mul_eq_zero.1 e1).resolve_left hb
  · exact (mul_eq_zero.1 e6).resolve_left hb'
  · exact (mul_eq_zero.1 e5).resolve_left hb
  · exact (mul_eq_zero.1 e4).resolve_left hb

/-- With Higgs field `b dz`, `b ≠ 0`, every `D`-closed invariant form is `D`-exact (Koszul). -/
theorem mem_range_d {b : ℂ} (hb : b ≠ 0) {x : Forms} (hx : (invariantForms b).d x = 0) :
    x ∈ LinearMap.range (invariantForms b).d := by
  rw [invariantForms_d_apply] at hx
  have hb' : starRingEnd ℂ b ≠ 0 := by simpa using hb
  have e1 : b * x 0 = 0 := by simpa using congrFun hx 1
  have e2 : b * x 2 - starRingEnd ℂ b * x 1 = 0 := by simpa using congrFun hx 3
  refine ⟨![x 1 / b, -(x 3 / starRingEnd ℂ b), 0, 0], ?_⟩
  rw [invariantForms_d_apply]
  funext k
  fin_cases k
  · exact ((mul_eq_zero.1 e1).resolve_left hb).symm
  · exact mul_div_cancel₀ _ hb
  · show starRingEnd ℂ b * (x 1 / b) = x 2
    rw [mul_div_assoc', div_eq_iff hb]
    linear_combination -e2
  · show b * 0 - starRingEnd ℂ b * -(x 3 / starRingEnd ℂ b) = x 3
    rw [mul_zero, zero_sub, mul_neg, neg_neg, mul_div_cancel₀ _ hb']

/-- The rank-one harmonic bundle `L_a = (𝒪, θ = a dz)`, flat metric, on an elliptic curve. -/
structure RankOne where
  /-- The Higgs field is `a dz`. -/
  a : ℂ

/-- Invariant forms with coefficients in `Hom(L_a, L_b)`; composition is the wedge product. -/
instance : Category RankOne where
  Hom _ _ := Forms
  id _ := one
  comp f g := wedge g f
  id_comp f := by
    show wedge f one = f
    funext k; fin_cases k <;> simp [wedge, one]
  comp_id f := by
    show wedge one f = f
    funext k; fin_cases k <;> simp [wedge, one]
  assoc f g h := by
    show wedge h (wedge g f) = wedge (wedge h g) f
    funext k; fin_cases k <;> simp [wedge] <;> ring

theorem comp_def {U V W : RankOne} (f : U ⟶ V) (g : V ⟶ W) : f ≫ g = wedge g f := rfl

theorem id_def (U : RankOne) : 𝟙 U = one := rfl

theorem wedge_add_right (g f f' : Forms) : wedge g (f + f') = wedge g f + wedge g f' := by
  funext k; fin_cases k <;> simp [wedge] <;> ring

theorem wedge_add_left (g g' f : Forms) : wedge (g + g') f = wedge g f + wedge g' f := by
  funext k; fin_cases k <;> simp [wedge] <;> ring

theorem wedge_smul_right (c : ℂ) (g f : Forms) : wedge g (c • f) = c • wedge g f := by
  funext k; fin_cases k <;> simp [wedge] <;> ring

theorem wedge_smul_left (c : ℂ) (g f : Forms) : wedge (c • g) f = c • wedge g f := by
  funext k; fin_cases k <;> simp [wedge] <;> ring

instance : Preadditive RankOne where
  homGroup _ _ := inferInstanceAs (AddCommGroup Forms)
  add_comp _ _ _ f f' g := wedge_add_right g f f'
  comp_add _ _ _ f g g' := wedge_add_left g g' f

instance : Linear ℂ RankOne where
  homModule _ _ := inferInstanceAs (Module ℂ Forms)
  smul_comp _ _ _ c f g := wedge_smul_right c g f
  comp_smul _ _ _ f c g := wedge_smul_left c g f

theorem hom_add_apply {U V : RankOne} (x y : U ⟶ V) (k : Fin 4) : (x + y) k = x k + y k := rfl

open Classical in
/-- The `L²`-orthogonal projection onto the harmonic invariant forms of `Hom(L_a, L_{a + b})`. -/
noncomputable def harmonicPart (b : ℂ) : Module.End ℂ Forms := if b = 0 then 1 else 0

/-- Simpson's category of harmonic bundles, realised on the rank-one bundles `(𝒪, a dz)` of an
elliptic curve with their invariant forms. -/
noncomputable def rankOneFormCategory : HarmonicBundle.FormCategory RankOne where
  forms U V := invariantForms (V.a - U.a)
  id_mem U k hk := by
    fin_cases k
    · exact absurd rfl hk
    all_goals rfl
  comp_mem {U V W i j f g} hf hg := by
    rw [comp_def, add_comm]
    exact wedge_mem hg hf
  dPrime_id U := by
    simp [HarmonicBundle.FormComplex.dPrime, invariantForms]
  dDoublePrime_id U := by
    simp [HarmonicBundle.FormComplex.dDoublePrime, invariantForms]
  dPrime_comp {U V W} f g := by
    rw [invariantForms_typeScale, comp_def, comp_def, comp_def]
    funext k
    fin_cases k <;> simp [HarmonicBundle.FormComplex.dPrime, invariantForms, wedgeDzBar, wedge,
      diag, degOf, hom_add_apply] <;> ring
  dDoublePrime_comp {U V W} f g := by
    rw [invariantForms_typeScale, comp_def, comp_def, comp_def]
    funext k
    fin_cases k <;> simp [HarmonicBundle.FormComplex.dDoublePrime, invariantForms, wedgeDz, wedge,
      diag, degOf, hom_add_apply] <;> ring
  harmonicProj U V := harmonicPart (V.a - U.a)
  harmonicProj_mem {U V} f := by
    by_cases hb : V.a - U.a = 0
    · rw [harmonicPart, if_pos hb]
      refine Submodule.mem_inf.2 ⟨LinearMap.mem_ker.2 ?_, LinearMap.mem_ker.2 ?_⟩
      · show (invariantForms (V.a - U.a)).d f = 0
        rw [invariantForms_d_apply, hb]; simp
      · show (invariantForms (V.a - U.a)).dStar f = 0
        rw [invariantForms_dStar_apply, hb]; simp
    · rw [harmonicPart, if_neg hb]
      exact Submodule.zero_mem _
  harmonicProj_of_mem {U V f} hf := by
    by_cases hb : V.a - U.a = 0
    · rw [harmonicPart, if_pos hb]; rfl
    · rw [harmonicPart, if_neg hb, eq_zero_of_mem_harmonicForms hb hf]; rfl
  harmonicProj_adjoint U V x y := by
    by_cases hb : V.a - U.a = 0
    · simp [harmonicPart, if_pos hb]
    · simp [harmonicPart, if_neg hb]
  sub_harmonicProj_mem_range {U V f} hf := by
    by_cases hb : V.a - U.a = 0
    · rw [harmonicPart, if_pos hb, Module.End.one_apply, sub_self]
      exact Submodule.zero_mem _
    · rw [harmonicPart, if_neg hb, LinearMap.zero_apply, sub_zero]
      exact mem_range_d hb hf

/-- The forms `Λ(dz, dz̄)` with coefficients in `Hom(L_0, L_1)` on an elliptic curve: Higgs field
`θ = dz`, so `D' = dz̄ ∧ -`, `D'' = dz ∧ -` are nonzero; `∂ = ∂̄ = 0` on invariant forms.
Catalogue: rt-def-harmonic-form. -/
noncomputable def higgsLineForms : HarmonicBundle.FormComplex Forms := invariantForms 1

/-- Simpson's `FormCategory` on the rank-one harmonic bundles `(𝒪, a dz)`, `a ∈ ℂ`, of an elliptic
curve: `ℋ(Hom(L_a, L_a)) = Λ(dz, dz̄)`, `ℋ(Hom(L_a, L_b)) = 0` for `a ≠ b`.
Catalogue: rt-def-d-g-c-harmonic-bundles-zero-differential-cohomology-class-mo. -/
noncomputable def rankOneHarmonicCategory : HarmonicBundle.FormCategory RankOne :=
  rankOneFormCategory

end RT.Witnesses.Geometry.Manifold.VectorBundle.HarmonicBundle
