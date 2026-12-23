import Canon.Lemmas.ComplementaryLemmas.CompletedEnveloping.Family
import Canon.RepresentationTheory.GeometricLanglands.Satake.Normalization
import Mathlib.CategoryTheory.Monoidal.Discrete
import Mathlib.Tactic.CategoryTheory.Monoidal.PureCoherence

universe u

noncomputable section

open CategoryTheory MonoidalCategory RootPairing LaurentSeries TensorProduct

namespace SatakeNormalizationSanity

/-- The multiplication pairing `ℤ × ℤ → ℤ` is perfect. -/
instance mulPerfPairInt : (LinearMap.mul ℤ ℤ).IsPerfPair where
  bijective_left := ⟨fun x y h => by simpa using LinearMap.congr_fun h 1,
    fun f => ⟨f 1, LinearMap.ext_ring (by simp)⟩⟩
  bijective_right := ⟨fun x y h => by simpa using LinearMap.congr_fun h 1,
    fun f => ⟨f 1, LinearMap.ext_ring (by simp)⟩⟩

/-- Roots `±2` of `SL₂`. -/
def sl2Root : Fin 2 ↪ ℤ :=
  ⟨![2, -2], fun i j h => by fin_cases i <;> fin_cases j <;> simp_all⟩

/-- Coroots `±1` of `SL₂`. -/
def sl2Coroot : Fin 2 ↪ ℤ :=
  ⟨![1, -1], fun i j h => by fin_cases i <;> fin_cases j <;> simp_all⟩

@[simp] lemma sl2Root_apply (i : Fin 2) : sl2Root i = ![2, -2] i := rfl
@[simp] lemma sl2Coroot_apply (i : Fin 2) : sl2Coroot i = ![1, -1] i := rfl

/-- The root datum of `SL₂`. -/
def sl2 : RootPairing (Fin 2) ℤ ℤ ℤ where
  toLinearMap := LinearMap.mul ℤ ℤ
  root := sl2Root
  coroot := sl2Coroot
  root_coroot_two i := by fin_cases i <;> norm_num
  reflectionPerm _ := Equiv.swap 0 1
  reflectionPerm_root i j := by
    fin_cases i <;> fin_cases j <;> norm_num [Equiv.swap_apply_def]
  reflectionPerm_coroot i j := by
    fin_cases i <;> fin_cases j <;> norm_num [Equiv.swap_apply_def]

/-- The base `Δ = {2}` of `SL₂`. -/
def sl2Base : sl2.Base where
  support := {0}
  linearIndepOn_root := by simp [sl2]
  linearIndepOn_coroot := by simp [sl2]
  root_mem_or_neg_mem i := by
    fin_cases i
    · exact Or.inl (AddSubmonoid.subset_closure (Set.mem_image_of_mem _ (by simp)))
    · exact Or.inr (AddSubmonoid.subset_closure ⟨0, by simp, by simp [sl2]⟩)
  coroot_mem_or_neg_mem i := by
    fin_cases i
    · exact Or.inl (AddSubmonoid.subset_closure (Set.mem_image_of_mem _ (by simp)))
    · exact Or.inr (AddSubmonoid.subset_closure ⟨0, by simp, by simp [sl2]⟩)

/-- Positivity is read off the coefficients on the simple roots. -/
lemma isPos_iff_of_eq_sum {ι M N : Type*} [AddCommGroup M] [AddCommGroup N]
    {P : RootPairing ι ℤ M N} (b : P.Base) {i : ι} {f : ι → ℤ}
    (h : P.root i = ∑ j ∈ b.support, f j • P.root j) :
    b.IsPos i ↔ 0 < ∑ j ∈ b.support, f j := by
  rw [Base.isPos_iff, Base.height_eq_sum h]

lemma sl2_flip_isPos_zero : sl2Base.flip.IsPos 0 :=
  Base.isPos_of_mem_support (by simp [sl2Base])

lemma sl2_flip_not_isPos_one : ¬ sl2Base.flip.IsPos 1 := by
  rw [isPos_iff_of_eq_sum sl2Base.flip (f := fun _ => -1)
    (by change sl2Coroot 1 = ∑ j ∈ sl2Base.support, (-1 : ℤ) • sl2Coroot j; simp [sl2Base])]
  simp [sl2Base]

/-- Test-object lemma: `2ρ = α^∨ = 1 ∈ Y`, the sum of the positive coroots of `SL₂`. -/
lemma sl2_twoRhoCheck : sl2Base.flip.twoRho = 1 := by
  classical
  unfold Base.twoRho
  rw [Finset.sum_eq_single_of_mem (0 : Fin 2)
    (Finset.mem_filter.2 ⟨Finset.mem_univ _, sl2_flip_isPos_zero⟩)]
  · change sl2Coroot 0 = 1
    simp
  · intro j hj hj0
    fin_cases j
    · exact absurd rfl hj0
    · exact absurd (Finset.mem_filter.1 hj).2 sl2_flip_not_isPos_one

/-- For `SL₂` the cocharacter `1 ∈ Y` (`= 2ρ`) evaluated at `s` sends `n` to `s^n`. -/
lemma cochar_apply {k : Type*} [CommRing k] (s : kˣ) (n : Multiplicative ℤ) :
    sl2.cocharacterValue (1 : ℤ) s n = s ^ Multiplicative.toAdd n := by
  simp [RootPairing.cocharacterValue, sl2]

/-- The form `c(x, y) = x y` on `X = ℤ`, with values in `ℚ`. -/
def mulForm : ℤ →+ ℤ →+ ℚ :=
  AddMonoidHom.mk' (fun x => AddMonoidHom.mk' (fun y => (x : ℚ) * y) fun y y' => by
    push_cast; ring) fun x x' => AddMonoidHom.ext fun y => by
      simp only [AddMonoidHom.mk'_apply, AddMonoidHom.add_apply]; push_cast; ring

@[simp] lemma mulForm_apply (x y : ℤ) : mulForm x y = (x : ℚ) * y := rfl

/-- `c(x, y) = x y` is an invariant form of `SL₂` (symmetric, and invariant under
`s_α : x ↦ -x`, on both arguments at once). -/
lemma mulForm_mem : mulForm ∈ sl2.reflectionInvariantForms ℚ := by
  refine ⟨fun x y => by simp [mul_comm], fun i x y => ?_⟩
  fin_cases i <;> simp [RootPairing.reflection_apply, sl2] <;> ring

/-- Roots `±(2, 0)` of `SL₂ × 𝔾_m`. -/
def sl2GmRoot : Fin 2 ↪ ℤ × ℤ :=
  ⟨![(2, 0), (-2, 0)], fun i j h => by fin_cases i <;> fin_cases j <;> simp_all⟩

/-- Coroots `±(x ↦ x₁)` of `SL₂ × 𝔾_m`. -/
def sl2GmCoroot : Fin 2 ↪ Module.Dual ℤ (ℤ × ℤ) :=
  ⟨![LinearMap.fst ℤ ℤ ℤ, -LinearMap.fst ℤ ℤ ℤ], fun i j h => by
    fin_cases i <;> fin_cases j
    all_goals first
      | rfl
      | (have := LinearMap.congr_fun h ((1, 0) : ℤ × ℤ); simp at this)⟩

@[simp] lemma sl2GmRoot_apply (i : Fin 2) : sl2GmRoot i = ![(2, 0), (-2, 0)] i := rfl
@[simp] lemma sl2GmCoroot_apply (i : Fin 2) :
    sl2GmCoroot i = ![LinearMap.fst ℤ ℤ ℤ, -LinearMap.fst ℤ ℤ ℤ] i := rfl

/-- The root datum of `SL₂ × 𝔾_m` on `X = ℤ²`, `Y = Hom(X, ℤ)`: roots `±(2, 0)`, coroots
`±(x ↦ x₁)`, so `s_α(x₁, x₂) = (-x₁, x₂)`. -/
def sl2Gm : RootDatum (Fin 2) (ℤ × ℤ) (Module.Dual ℤ (ℤ × ℤ)) where
  toLinearMap := Module.Dual.eval ℤ (ℤ × ℤ)
  root := sl2GmRoot
  coroot := sl2GmCoroot
  root_coroot_two i := by fin_cases i <;> simp
  reflectionPerm _ := Equiv.swap 0 1
  reflectionPerm_root i j := by fin_cases i <;> fin_cases j <;> simp
  reflectionPerm_coroot i j := by fin_cases i <;> fin_cases j <;> ext <;> simp

/-- The form `c(x, y) = x₁ y₂` on `ℤ²`, with values in `ℚ`; it is not symmetric. -/
def offDiagForm : ℤ × ℤ →+ ℤ × ℤ →+ ℚ :=
  AddMonoidHom.mk' (fun x => AddMonoidHom.mk' (fun y => (x.1 : ℚ) * y.2) fun y y' => by
    simp only [Prod.snd_add]; push_cast; ring) fun x x' => AddMonoidHom.ext fun y => by
      simp only [AddMonoidHom.mk'_apply, AddMonoidHom.add_apply, Prod.fst_add]; push_cast; ring

@[simp] lemma offDiagForm_apply (x y : ℤ × ℤ) : offDiagForm x y = (x.1 : ℚ) * y.2 := rfl

/-- Non-instance (symmetry): for every root datum on `X = ℤ²` (of any rank, so also the torus,
where invariance is vacuous), the non-symmetric form `c(x, y) = x₁ y₂` is not an invariant
form: `c((1, 0), (0, 1)) = 1 ≠ 0 = c((0, 1), (1, 0))`. -/
theorem offDiagForm_not_mem {ι Y : Type*} [AddCommGroup Y] (P : RootDatum ι (ℤ × ℤ) Y) :
    offDiagForm ∉ P.reflectionInvariantForms ℚ := fun hc => by
  have h := hc.1 (1, 0) (0, 1)
  simp at h

/-- The form `c(x, y) = x₁ y₂ + x₂ y₁` on `ℤ²`, with values in `ℚ`; it is symmetric. -/
def symmOffDiagForm : ℤ × ℤ →+ ℤ × ℤ →+ ℚ :=
  AddMonoidHom.mk' (fun x => AddMonoidHom.mk' (fun y => (x.1 : ℚ) * y.2 + (x.2 : ℚ) * y.1)
    fun y y' => by simp only [Prod.fst_add, Prod.snd_add]; push_cast; ring)
    fun x x' => AddMonoidHom.ext fun y => by
      simp only [AddMonoidHom.mk'_apply, AddMonoidHom.add_apply, Prod.fst_add, Prod.snd_add]
      push_cast; ring

@[simp] lemma symmOffDiagForm_apply (x y : ℤ × ℤ) :
    symmOffDiagForm x y = (x.1 : ℚ) * y.2 + (x.2 : ℚ) * y.1 := rfl

/-- Non-instance (reflection invariance): for `SL₂ × 𝔾_m` on `ℤ²` (`s_α(x₁, x₂) = (-x₁, x₂)`),
the symmetric form `c(x, y) = x₁ y₂ + x₂ y₁` is not an invariant form:
`c(s_α(1, 0), s_α(0, 1)) = -1 ≠ 1 = c((1, 0), (0, 1))`. -/
theorem symmOffDiagForm_not_mem : symmOffDiagForm ∉ sl2Gm.reflectionInvariantForms ℚ :=
  fun hc => by
  have h := hc.2 0 (1, 0) (0, 1)
  simp [RootPairing.reflection_apply, sl2Gm] at h
  norm_num at h

section Generic

variable {k : Type u} [Field k] [CharZero k] {𝒞 : Type*} [Category 𝒞] [MonoidalCategory 𝒞]
  {h : 𝒞 ⥤ ModuleCat.{u} k} [h.Monoidal] {grading : ∀ M : 𝒞, ℤ → Submodule k (h.obj M)}
  {IC : ℤ → 𝒞} {LG : Type*} [Group LG] {torus : (Multiplicative ℤ →* kˣ) →* LG}

/-- Characterisation: `κ` is an isomorphism onto the tensor automorphisms of `h`, so each tensor
automorphism has exactly one preimage in `^LG(k)`. -/
theorem existsUnique_kappa {ι X Y : Type*} [Fintype ι] [AddCommGroup X] [AddCommGroup Y]
    {P : RootDatum ι X Y} {b : P.Base} {IC : X → 𝒞}
    {ν : P.reflectionInvariantForms k →ₗ[k] (h ⟶ h)} {torus : (Multiplicative X →* kˣ) →* LG}
    {negRoot : ι → Multiplicative k →* LG}
    (S : SatakeNormalization h grading b IC ν LG torus negRoot) (e : Aut h)
    (he : NatTrans.IsMonoidal e.hom) : ∃! g : LG, S.κ g = e := by
  obtain ⟨g, hg⟩ := S.surjective e he
  exact ⟨g, hg, fun g' hg' => S.injective (hg'.trans hg.symm)⟩

/-- Characterisation (consistency of (i) and (ii)): for `χ` dominant, the cocharacter `2ρ` acts on
the extreme piece `h_{-⟨χ, 2ρ⟩}(I_χ)` by `s^{⟨χ, 2ρ⟩}`, read off from (ii), as (i) also says. -/
theorem extreme_piece_twoRho {ι X Y : Type*} [Fintype ι] [AddCommGroup X] [AddCommGroup Y]
    {P : RootDatum ι X Y} {b : P.Base} {IC : X → 𝒞}
    {ν : P.reflectionInvariantForms k →ₗ[k] (h ⟶ h)} {torus : (Multiplicative X →* kˣ) →* LG}
    {negRoot : ι → Multiplicative k →* LG}
    (S : SatakeNormalization h grading b IC ν LG torus negRoot) (χ : X)
    (hχ : ∀ i ∈ b.support, 0 ≤ P.toLinearMap χ (P.coroot i)) (s : kˣ) (x : h.obj (IC χ))
    (hx : x ∈ grading (IC χ) (-P.toLinearMap χ b.flip.twoRho)) :
    ((S.κ (torus (P.cocharacterValue b.flip.twoRho s))).hom.app (IC χ)).hom x =
      ((s ^ P.toLinearMap χ b.flip.twoRho : kˣ) : k) • x := by
  rw [S.highestWeight χ hχ _ x hx]
  simp [RootPairing.cocharacterValue]

/-- Degenerate case (rank zero, no simple roots): `ν(c)` acts by `0` on every `h(M)`. -/
theorem rankZero_nu_eq_zero {ι X Y : Type*} [Fintype ι] [IsEmpty ι] [AddCommGroup X]
    [AddCommGroup Y] {P : RootDatum ι X Y} {b : P.Base} {IC : X → 𝒞}
    {ν : P.reflectionInvariantForms k →ₗ[k] (h ⟶ h)} {torus : (Multiplicative X →* kˣ) →* LG}
    {negRoot : ι → Multiplicative k →* LG}
    (S : SatakeNormalization h grading b IC ν LG torus negRoot)
    (c : P.reflectionInvariantForms k) (M : 𝒞) : ((ν c).app M).hom = 0 := by
  rw [← S.principalNilpotent c M, Finset.eq_empty_of_isEmpty b.support, Finset.sum_empty]

variable {ν : sl2.reflectionInvariantForms k →ₗ[k] (h ⟶ h)}
  {negRoot : Fin 2 → Multiplicative k →* LG}

/-- Characterisation (rank one): in every normalisation of the `SL₂` datum, `t ∈ ^LH(k)` acts on
`h_a` by `t(-a)`; (i) alone forces `κ` on `^LH`, as `t = (t(1))^{2ρ}`. -/
theorem rankOne_torus_smul (S : SatakeNormalization h grading sl2Base IC ν LG torus negRoot)
    (t : Multiplicative ℤ →* kˣ) (M : 𝒞) (a : ℤ) (x : h.obj M) (hx : x ∈ grading M a) :
    ((S.κ (torus t)).hom.app M).hom x = (t (.ofAdd (-a)) : k) • x := by
  have ht : t = sl2.cocharacterValue sl2Base.flip.twoRho (t (.ofAdd 1)) := by
    rw [sl2_twoRhoCheck]
    refine MonoidHom.ext fun n => ?_
    rw [cochar_apply, ← map_zpow, ← ofAdd_zsmul, smul_eq_mul, mul_one, ofAdd_toAdd]
  have h := S.twoRho_smul (t (.ofAdd 1)) M a x hx
  rw [← ht, ← map_zpow, ← ofAdd_zsmul, smul_eq_mul, mul_one] at h
  exact h

/-- Characterisation (rank one, (iii)): in every normalisation of the `SL₂` datum, with the one
simple root `α = 2`, `ν(c)` acts on `h(M)` as `½ c(α, α) N_α = 2 c(1, 1) N_α`. -/
theorem rankOne_nu_eq (S : SatakeNormalization h grading sl2Base IC ν LG torus negRoot)
    (c : sl2.reflectionInvariantForms k) (M : 𝒞) :
    ((ν c).app M).hom = (2 * (c : ℤ →+ ℤ →+ k) 1 1) • S.dRoot 0 M := by
  have h2 : (c : ℤ →+ ℤ →+ k) 2 2 = 4 * (c : ℤ →+ ℤ →+ k) 1 1 := by
    rw [show (2 : ℤ) = 1 + 1 from rfl]
    simp only [map_add, AddMonoidHom.add_apply]
    ring
  rw [← S.principalNilpotent c M, show sl2Base.support = {0} from rfl, Finset.sum_singleton,
    show sl2.root 0 = 2 from rfl, h2]
  congr 1
  ring

end Generic

/-- The test category `Discrete ℤ`, `m ⊗ n = m + n`. -/
abbrev Lat : Type := Discrete (Multiplicative ℤ)

/-- The fibre functor: every `h(n)` is the line `ℚ`. -/
def lineFunctor : Lat ⥤ ModuleCat.{0} ℚ := (Functor.const Lat).obj (𝟙_ (ModuleCat.{0} ℚ))

/-- `h` is monoidal through `λ : ℚ ⊗ ℚ ≅ ℚ`. -/
instance lineFunctorMonoidal : lineFunctor.Monoidal :=
  Functor.CoreMonoidal.toMonoidal
    { εIso := Iso.refl _
      μIso := fun _ _ => λ_ (𝟙_ (ModuleCat.{0} ℚ))
      μIso_hom_natural_left := fun _ _ => by simp [lineFunctor]
      μIso_hom_natural_right := fun _ _ => by simp [lineFunctor]
      associativity := fun _ _ _ => by
        simp [lineFunctor]
        try monoidal_coherence
      left_unitality := fun _ => by simp [lineFunctor]
      right_unitality := fun _ => by
        simp [lineFunctor]
        try monoidal_coherence }

/-- `h_a(n) = h(n)` if `a = -n`, else `0`. -/
def lineGrading (M : Lat) (a : ℤ) : Submodule ℚ (lineFunctor.obj M) :=
  if a = -Multiplicative.toAdd M.as then ⊤ else ⊥

/-- `I_χ = χ`. -/
def lineIC (χ : ℤ) : Lat := ⟨Multiplicative.ofAdd χ⟩

/-- `c ↦ c(1, 1)`. -/
def evalOne : sl2.reflectionInvariantForms ℚ →ₗ[ℚ] ℚ where
  toFun c := (c : ℤ →+ ℤ →+ ℚ) 1 1
  map_add' _ _ := rfl
  map_smul' _ _ := rfl

/-- `ν(c) = c(1, 1) 𝟙`, so `ν(xy) = 𝟙`. -/
def nuMul : sl2.reflectionInvariantForms ℚ →ₗ[ℚ] (lineFunctor ⟶ lineFunctor) :=
  LinearMap.toSpanSingleton ℚ _ (𝟙 lineFunctor) ∘ₗ evalOne

/-- Non-instance exercising (iii) and `N_α`: on the line functor with `ν(c) = c(1, 1) 𝟙`, no
normalisation exists, whatever `^LG`, torus and root subgroups: (iii) at `c = xy` reads
`2 N_α = 𝟙` on the line `h(0)`, while `N_α` is nilpotent. -/
theorem isEmpty_of_nu_mulForm {LG : Type*} [Group LG] (torus : (Multiplicative ℤ →* ℚˣ) →* LG)
    (negRoot : Fin 2 → Multiplicative ℚ →* LG) :
    IsEmpty (SatakeNormalization lineFunctor lineGrading sl2Base lineIC nuMul LG torus
      negRoot) := by
  refine ⟨fun S => ?_⟩
  have hν := rankOne_nu_eq S ⟨mulForm, mulForm_mem⟩ (lineIC 0)
  obtain ⟨d, hd, -⟩ := S.negRoot_exp 0 (lineIC 0)
  have h1 : ((nuMul ⟨mulForm, mulForm_mem⟩).app (lineIC 0)).hom = 1 := by
    simp [nuMul, evalOne]
    rfl
  rw [h1] at hν
  have h0 : (1 : Module.End ℚ (lineFunctor.obj (lineIC 0))) = 0 := by
    rw [← one_pow d, hν, smul_pow, hd, smul_zero]
  have h10 : ((1 : ℚ) : ℚ) = 0 := LinearMap.congr_fun h0 (1 : ℚ)
  exact one_ne_zero h10

/-- The rank-one problem on the line functor with the abelian `^LG = ^LH = Hom(ℤ, ℚˣ)`. -/
abbrev ToyNormalization (ν : sl2.reflectionInvariantForms ℚ →ₗ[ℚ] (lineFunctor ⟶ lineFunctor))
    (negRoot : Fin 2 → Multiplicative ℚ →* (Multiplicative ℤ →* ℚˣ)) : Type :=
  SatakeNormalization lineFunctor lineGrading sl2Base lineIC ν (Multiplicative ℤ →* ℚˣ)
    (MonoidHom.id _) negRoot

/-- Non-instance: an abelian `^LG` with the root datum of `SL₂` has no injective root subgroup of
weight `-α`; conjugation by `t = 2^{(·)}` fixes `u_{-α}(1)` but sends it to `u_{-α}(1/4)`. -/
theorem toy_normalization_isEmpty
    (ν : sl2.reflectionInvariantForms ℚ →ₗ[ℚ] (lineFunctor ⟶ lineFunctor))
    (negRoot : Fin 2 → Multiplicative ℚ →* (Multiplicative ℤ →* ℚˣ)) :
    IsEmpty (ToyNormalization ν negRoot) := by
  refine ⟨fun S => ?_⟩
  have h := S.negRoot_torus 0 (zpowersHom ℚˣ (Units.mk0 2 two_ne_zero)) (.ofAdd 1)
  rw [mul_inv_cancel_comm] at h
  have h2 := congrArg Multiplicative.toAdd (S.negRoot_injective 0 h)
  norm_num [sl2, zpowersHom_apply] at h2

/-- Multiplication by a unit on the line. -/
def scalarIso (u : ℚˣ) : (𝟙_ (ModuleCat.{0} ℚ)) ≅ 𝟙_ (ModuleCat.{0} ℚ) where
  hom := ModuleCat.ofHom ((u : ℚ) • LinearMap.id)
  inv := ModuleCat.ofHom ((↑u⁻¹ : ℚ) • LinearMap.id)
  hom_inv_id := by ext; simp
  inv_hom_id := by ext; simp

/-- `κ(t)` acts on `h(n)` by `t(n)`. -/
def kappa : (Multiplicative ℤ →* ℚˣ) →* Aut lineFunctor where
  toFun t := Discrete.natIso fun n => scalarIso (t n.as)
  map_one' := by
    apply Iso.ext; apply NatTrans.ext; funext M
    apply ModuleCat.hom_ext; apply LinearMap.ext; intro x
    change ((1 : Multiplicative ℤ →* ℚˣ) M.as : ℚ) • x = x
    simp
  map_mul' t t' := by
    apply Iso.ext; apply NatTrans.ext; funext M
    apply ModuleCat.hom_ext; apply LinearMap.ext; intro x
    change ((t * t') M.as : ℚ) • x = (t M.as : ℚ) • ((t' M.as : ℚ) • x)
    simp [mul_smul]

@[simp] lemma kappa_app (t : Multiplicative ℤ →* ℚˣ) (M : Lat) (x : lineFunctor.obj M) :
    ((kappa t).hom.app M).hom x = (t M.as : ℚ) • x := rfl

lemma hom_apply_eq {A B : Lat} (φ : lineFunctor.obj A ⟶ lineFunctor.obj B) (x : ℚ) :
    φ.hom x = x • φ.hom (1 : ℚ) :=
  calc φ.hom x = φ.hom ((x • (1 : ℚ) : ℚ)) := by simp
    _ = x • φ.hom (1 : ℚ) := map_smul φ.hom x (1 : ℚ)

/-- The scalar by which a map of lines acts. -/
def val {A B : Lat} (φ : lineFunctor.obj A ⟶ lineFunctor.obj B) : ℚ := φ.hom (1 : ℚ)

theorem kappa_isMonoidal (t : Multiplicative ℤ →* ℚˣ) : NatTrans.IsMonoidal (kappa t).hom where
  unit := by
    apply ModuleCat.hom_ext; apply LinearMap.ext; intro x
    change ((t 1 : ℚˣ) : ℚ) • x = x
    simp
  tensor X Y := by
    apply ModuleCat.MonoidalCategory.tensor_ext; intro (a : ℚ) (b : ℚ)
    change ((t (X.as * Y.as) : ℚˣ) : ℚ) * ((a : ℚ) * (b : ℚ)) =
      ((t X.as : ℚ) * (a : ℚ)) * ((t Y.as : ℚ) * (b : ℚ))
    rw [map_mul, Units.val_mul]; ring

/-- The root datum of `𝔾_m`: `X = Y = ℤ`, no roots. -/
def gmRootDatum : RootPairing (Fin 0) ℤ ℤ ℤ where
  toLinearMap := LinearMap.mul ℤ ℤ
  root := ⟨Fin.elim0, fun i => i.elim0⟩
  coroot := ⟨Fin.elim0, fun i => i.elim0⟩
  root_coroot_two i := i.elim0
  reflectionPerm i := i.elim0
  reflectionPerm_root i := i.elim0
  reflectionPerm_coroot i := i.elim0

/-- The (empty) base of `𝔾_m`. -/
def gmBase : gmRootDatum.Base where
  support := ∅
  linearIndepOn_root := by simp
  linearIndepOn_coroot := by simp
  root_mem_or_neg_mem i := i.elim0
  coroot_mem_or_neg_mem i := i.elim0

/-- For a torus `2ρ = 0`. -/
lemma gm_twoRhoCheck : gmBase.flip.twoRho = 0 := by
  classical
  unfold Base.twoRho
  exact Finset.sum_eq_zero fun i _ => i.elim0

/-- The grading of `H^*(Gr_{𝔾_m}, δ_n)`: every `h(n)` sits in degree `0` (`Gr_{𝔾_m}` is
discrete). -/
def gmGrading (M : Lat) (a : ℤ) : Submodule ℚ (lineFunctor.obj M) :=
  if a = 0 then ⊤ else ⊥

lemma kappa_injective : Function.Injective kappa := by
  intro t t' h
  refine MonoidHom.ext fun n => Units.ext ?_
  have h2 : (t n : ℚ) * 1 = (t' n : ℚ) * 1 :=
    congrArg (fun e : Aut lineFunctor => (e.hom.app ⟨n⟩).hom (1 : ℚ)) h
  simpa using h2

lemma kappa_surjective (e : Aut lineFunctor) (he : NatTrans.IsMonoidal e.hom) :
    ∃ t, kappa t = e := by
  have hff' : ∀ n : Multiplicative ℤ, val (e.hom.app ⟨n⟩) * val (e.inv.app ⟨n⟩) = 1 :=
    fun n => by
    have h : (e.hom.app ⟨n⟩).hom ((e.inv.app ⟨n⟩).hom (1 : ℚ)) = (1 : ℚ) :=
      congrArg (fun φ => φ.hom (1 : ℚ)) (e.inv_hom_id_app ⟨n⟩)
    rw [hom_apply_eq (e.hom.app ⟨n⟩) ((e.inv.app ⟨n⟩).hom (1 : ℚ))] at h
    rw [mul_comm]; exact h
  have h1 : val (e.hom.app ⟨1⟩) = 1 :=
    congrArg (fun φ => φ.hom (1 : ℚ)) he.unit
  have hmul : ∀ m n : Multiplicative ℤ,
      val (e.hom.app ⟨m * n⟩) = val (e.hom.app ⟨m⟩) * val (e.hom.app ⟨n⟩) := fun m n => by
    have h := congrArg (fun φ => φ.hom ((1 : ℚ) ⊗ₜ[ℚ] (1 : ℚ))) (he.tensor ⟨m⟩ ⟨n⟩)
    change (e.hom.app ⟨m * n⟩).hom ((1 : ℚ) * 1) =
      val (e.hom.app ⟨m⟩) * val (e.hom.app ⟨n⟩) at h
    exact (congrArg (e.hom.app ⟨m * n⟩).hom (mul_one (1 : ℚ)).symm).trans h
  let T : Multiplicative ℤ →* ℚˣ :=
    { toFun := fun n => ⟨val (e.hom.app ⟨n⟩), val (e.inv.app ⟨n⟩), hff' n,
        by rw [mul_comm]; exact hff' n⟩
      map_one' := Units.ext h1
      map_mul' := fun m n => Units.ext (hmul m n) }
  refine ⟨T, ?_⟩
  apply Iso.ext; apply NatTrans.ext; funext M
  obtain ⟨n⟩ := M
  apply ModuleCat.hom_ext; apply LinearMap.ext; intro x
  rw [kappa_app, hom_apply_eq (e.hom.app ⟨n⟩) x]
  exact mul_comm (val (e.hom.app ⟨n⟩)) (x : ℚ)

lemma gmGrading_isInternal (M : Lat) : DirectSum.IsInternal (gmGrading M) := by
  rw [DirectSum.isInternal_submodule_iff_iSupIndep_and_iSup_eq_top]
  refine ⟨fun i => ?_, eq_top_iff.2 (le_iSup_of_le 0 (by simp [gmGrading]))⟩
  by_cases hi : i = 0
  · have : (⨆ (j) (_ : j ≠ i), gmGrading M j) = ⊥ := by
      refine le_bot_iff.1 (iSup₂_le fun j hj => ?_)
      subst hi
      simp [gmGrading, hj]
    rw [this]; exact disjoint_bot_right
  · rw [gmGrading, if_neg hi]; exact disjoint_bot_left

/-- The Satake normalization for `𝔾_m`. `Gr_{𝔾_m}` is discrete with
components `n ∈ ℤ`, each a point, so the simple spherical sheaves are the `δ_n = I_n` with
`δ_m ⋆ δ_n = δ_{m+n}` (the category `Discrete ℤ`), `h(δ_n) = H^*(pt) = ℚ` in degree `0`, and
`^LG = ^LH = 𝔾_m`, `^LG(ℚ) = Hom(ℤ, ℚˣ)`, acting on `h(δ_n)` by `t ↦ t(n)`. There are no roots,
`2ρ = 0`, `c ∈ (Sym²𝔤*)^G = ℚ` is `c(x, y) = c x y`, and `ν(c) ∈ H²(Gr_{𝔾_m}) = 0`. With
`ι = Fin 0`, (iii) and every root-subgroup law hold vacuously and (i) reads `1 = s^0`. -/
def gmSatakeNormalization :
    SatakeNormalization lineFunctor gmGrading gmBase lineIC 0 (Multiplicative ℤ →* ℚˣ)
      (MonoidHom.id _) (fun i => i.elim0) where
  κ := kappa
  isMonoidal := kappa_isMonoidal
  injective := kappa_injective
  surjective := kappa_surjective
  isInternal := gmGrading_isInternal
  torus_injective := Function.injective_id
  negRoot_injective i := i.elim0
  negRoot_torus i := i.elim0
  twoRho_smul s M a x hx := by
    rw [gm_twoRhoCheck]
    by_cases ha : a = 0
    · subst ha
      rw [kappa_app, MonoidHom.id_apply]
      simp [RootPairing.cocharacterValue]
    · have hx0 : x = 0 := by simpa [gmGrading, ha] using hx
      subst hx0; simp
  highestWeight χ _ t x _ := rfl
  dRoot i := i.elim0
  negRoot_exp i := i.elim0
  principalNilpotent c M := by simp [gmBase]

attribute [local instance 100] LieRing.ofAssociativeRing

/-- The Hayashi bracket may be computed from any lifts: if `π zl = z`, `π al = z'` and
`[zl, al] = h w`, then `{z, z'} = π w`. -/
lemma hayashiBracket_eq {A A₀ : Type*} [Ring A] [Ring A₀] (D : FlatDeformation A A₀)
    (z z' : Subring.center A₀) {zl al w : A} (hz : D.π zl = z) (ha : D.π al = z')
    (hw : zl * al - al * zl = D.h * w) : D.hayashiBracket z z' = D.π w := by
  have hπh : D.π D.h = 0 := (D.π_eq_zero_iff D.h).2 ⟨1, (mul_one _).symm⟩
  have hπ : D.π (Function.surjInv D.π_surjective (z : A₀) *
      Function.surjInv D.π_surjective (z' : A₀) - Function.surjInv D.π_surjective (z' : A₀) *
      Function.surjInv D.π_surjective (z : A₀)) = 0 := by
    rw [map_sub, map_mul, map_mul, Function.surjInv_eq D.π_surjective,
      Function.surjInv_eq D.π_surjective, Subring.mem_center_iff.1 z.2, sub_self]
  have ex := (D.π_eq_zero_iff _).1 hπ
  have hX : D.hayashiBracket z z' = D.π ex.choose := rfl
  obtain ⟨c1, hc1⟩ := (D.π_eq_zero_iff (Function.surjInv D.π_surjective (z : A₀) - zl)).1
    (by rw [map_sub, Function.surjInv_eq D.π_surjective, hz, sub_self])
  obtain ⟨c2, hc2⟩ := (D.π_eq_zero_iff (Function.surjInv D.π_surjective (z' : A₀) - al)).1
    (by rw [map_sub, Function.surjInv_eq D.π_surjective, ha, sub_self])
  have hZ : Function.surjInv D.π_surjective (z : A₀) = zl + D.h * c1 := by rw [← hc1]; abel
  have hA : Function.surjInv D.π_surjective (z' : A₀) = al + D.h * c2 := by rw [← hc2]; abel
  have hl1 : zl * D.h = D.h * zl := (D.h_mul_comm zl).symm
  have hl2 : al * D.h = D.h * al := (D.h_mul_comm al).symm
  have e : Function.surjInv D.π_surjective (z : A₀) * Function.surjInv D.π_surjective (z' : A₀) -
      Function.surjInv D.π_surjective (z' : A₀) * Function.surjInv D.π_surjective (z : A₀) =
      D.h * (w + ((zl * c2 - c2 * zl) + (c1 * al - al * c1) +
        (c1 * (D.h * c2) - c2 * (D.h * c1)))) := by
    calc _ = (zl * al - al * zl) + (zl * D.h * c2 - D.h * c2 * zl) +
          (D.h * c1 * al - al * D.h * c1) + (D.h * c1 * (D.h * c2) - D.h * c2 * (D.h * c1)) := by
          rw [hZ, hA]; noncomm_ring
      _ = D.h * w + (D.h * zl * c2 - D.h * c2 * zl) + (D.h * c1 * al - D.h * al * c1) +
          (D.h * c1 * (D.h * c2) - D.h * c2 * (D.h * c1)) := by rw [hw, hl1, hl2]
      _ = _ := by noncomm_ring
  have hq : ex.choose = w + ((zl * c2 - c2 * zl) + (c1 * al - al * c1) +
      (c1 * (D.h * c2) - c2 * (D.h * c1))) :=
    sub_eq_zero.1 (D.h_mul_eq_zero _ (by rw [mul_sub, ← ex.choose_spec, e, sub_self]))
  have hc2' := Subring.mem_center_iff.1 z.2 (D.π c2)
  have hc1' := Subring.mem_center_iff.1 z'.2 (D.π c1)
  rw [hX, hq]
  simp only [map_add, map_sub, map_mul, hz, ha, hπh, zero_mul, mul_zero, hc2', hc1', sub_self,
    add_zero]

section TwistedFamily

open ComplementaryLemmas

variable {k : Type*} [Field k] [CharZero k] {g : Type*} [LieRing g] [LieAlgebra k g]
  [FiniteDimensional k g] {b : LinearMap.BilinForm k g} {A A₀ : Type*} [Ring A] [Algebra k A]
  [Ring A₀] (F : LieAlgebra.TwistedEnvelopingFamily k g b A A₀)

/-- The loops `φ : 𝔤 ⊗ K → A` in the algebra of a `b`-family. -/
def loops : LieAlgebra.formalLoopAlgebra k g →ₗ[k] A :=
  F.equiv.toLinearMap ∘ₗ (CompletedKacMoodyFamily.ofLie ..).toLinearMap ∘ₗ sectionMap _

/-- The relation of the levels `c + hb`: `[φu, φw] = φ[u, w] + Res c(du, w) + h Res b(du, w)`. -/
theorem loops_lie (u w : LieAlgebra.formalLoopAlgebra k g) :
    loops F u * loops F w - loops F w * loops F u = loops F ⁅u, w⁆ +
      algebraMap k A ((residuePairing k).tmul (LieAlgebra.kacMoodyForm k g) u w) +
        F.h * algebraMap k A ((residuePairing k).tmul b u w) := by
  have h := congrArg F.equiv (CompletedKacMoodyFamily.ofLie_loop_commutator k g
    (LieAlgebra.kacMoodyForm k g) b (kacMoodyForm_lieInvariant k g) (kacMoodyForm_isSymm k g)
    F.lieInvariant F.isSymm u w)
  rw [map_sub, map_mul, map_mul, map_add, map_add, map_mul, AlgEquiv.commutes, AlgEquiv.commutes,
    F.equiv_parameter] at h
  exact h

/-- There is a family for every form `b`, and the value at `h = 0` is the completed enveloping algebra of
the critical level. -/
theorem nonempty_twistedEnvelopingFamily (hb : b.lieInvariant g) (hbs : b.IsSymm) :
    Nonempty (LieAlgebra.TwistedEnvelopingFamily k g b
      (CompletedKacMoodyFamily k g (LieAlgebra.kacMoodyForm k g) b (kacMoodyForm_lieInvariant k g)
        (kacMoodyForm_isSymm k g) hb hbs)
      (CompletedKacMoody k g (LieAlgebra.kacMoodyForm k g) (kacMoodyForm_lieInvariant k g)
        (kacMoodyForm_isSymm k g))) :=
  ⟨twistedEnvelopingFamily hb hbs⟩

/-- The algebra of a family is determined by the form. -/
theorem nonempty_algEquiv {k g A A₀ A' A₀' : Type} [Field k] [CharZero k] [LieRing g] [LieAlgebra k g]
    [FiniteDimensional k g] {b : LinearMap.BilinForm k g} [Ring A] [Algebra k A] [Ring A₀] [Ring A']
    [Algebra k A'] [Ring A₀'] (F : LieAlgebra.TwistedEnvelopingFamily k g b A A₀)
    (F' : LieAlgebra.TwistedEnvelopingFamily k g b A' A₀') : Nonempty (A ≃ₐ[k] A') :=
  ⟨F.equiv.symm.trans F'.equiv⟩

include F in
/-- The algebra at `h = 0` is determined by the form. -/
theorem nonempty_ringEquiv {A' A₀' : Type*} [Ring A'] [Algebra k A'] [Ring A₀']
    (F' : LieAlgebra.TwistedEnvelopingFamily k g b A' A₀') : Nonempty (A₀ ≃+* A₀') := by
  let e := F.equiv.symm.trans F'.equiv
  have he : e F.h = F'.h := by
    rw [← F'.equiv_parameter, ← F.equiv_parameter]
    exact congrArg F'.equiv (F.equiv.symm_apply_apply _)
  have h0 (a : A) : F'.π (e a) = 0 ↔ F.π a = 0 := by
    rw [F.π_eq_zero_iff, F'.π_eq_zero_iff, ← he]
    refine ⟨fun ⟨b, hb⟩ => ⟨e.symm b, e.injective ?_⟩, fun ⟨b, hb⟩ => ⟨e b, by rw [hb, map_mul]⟩⟩
    rw [hb, map_mul, e.apply_symm_apply]
  let f : A₀ →+* A₀' := F.π.liftOfSurjective F.π_surjective
    ⟨F'.π.comp (e : A →+* A'), fun a ha => (h0 a).2 ha⟩
  have hf (a : A) : f (F.π a) = F'.π (e a) := RingHom.liftOfRightInverse_comp_apply ..
  refine ⟨RingEquiv.ofBijective f ⟨(injective_iff_map_eq_zero f).2 fun x hx => ?_, fun y => ?_⟩⟩
  · obtain ⟨a, rfl⟩ := F.π_surjective x
    exact (h0 a).1 (hf a ▸ hx)
  · obtain ⟨a, rfl⟩ := F'.π_surjective y
    exact ⟨F.π (e.symm a), by rw [hf, e.apply_symm_apply]⟩

end TwistedFamily

/-- `ℚ` is an abelian Lie algebra, so `c = -½ Tr(ad · ad) = 0`. -/
lemma kacMoodyForm_rat : LieAlgebra.kacMoodyForm ℚ ℚ = 0 := by
  have : LieModule.IsTrivial ℚ ℚ := ⟨fun x y => by rw [Ring.lie_def, mul_comm, sub_self]⟩
  simp only [LieAlgebra.kacMoodyForm, killingForm, LieModule.traceForm_eq_zero_of_isTrivial,
    smul_zero]

lemma residue_c_zero (u w : LieAlgebra.formalLoopAlgebra ℚ ℚ) :
    (residuePairing ℚ).tmul (LieAlgebra.kacMoodyForm ℚ ℚ) u w = 0 := by
  simp only [kacMoodyForm_rat, LinearMap.BilinForm.tmul, TensorProduct.tmul_zero, map_zero,
    LinearMap.zero_apply]

lemma loop_lie_rat (u w : LieAlgebra.formalLoopAlgebra ℚ ℚ) : ⁅u, w⁆ = 0 := by
  induction u using TensorProduct.induction_on with
  | zero => exact zero_lie (L := LieAlgebra.formalLoopAlgebra ℚ ℚ) w
  | add u u' hu hu' =>
    exact (add_lie (L := LieAlgebra.formalLoopAlgebra ℚ ℚ) u u' w).trans
      ((congrArg₂ (· + ·) hu hu').trans (add_zero 0))
  | tmul f x =>
    induction w using TensorProduct.induction_on with
    | zero => exact lie_zero (L := LieAlgebra.formalLoopAlgebra ℚ ℚ) (f ⊗ₜ[ℚ] x)
    | add w w' hw hw' =>
      exact (lie_add (L := LieAlgebra.formalLoopAlgebra ℚ ℚ) (f ⊗ₜ[ℚ] x) w w').trans
        ((congrArg₂ (· + ·) hw hw').trans (add_zero 0))
    | tmul f' y =>
      rw [LieAlgebra.ExtendScalars.bracket_tmul, Ring.lie_def, mul_comm x y, sub_self,
        TensorProduct.tmul_zero]

/-- Test (Heisenberg case): for `𝔤 = ℚ` abelian, in every `b`-family, if `π φ(u)` and `π φ(w)`
are central then `{π φ(u), π φ(w)}_b = Res b(du, w)` (a bracket of `U′^{hb}`, not of `U′^c`). -/
theorem poissonBracket_abelian {A A₀ : Type*} [Ring A] [Algebra ℚ A] [Ring A₀]
    {b : LinearMap.BilinForm ℚ ℚ} (F : LieAlgebra.TwistedEnvelopingFamily ℚ ℚ b A A₀)
    (u w : LieAlgebra.formalLoopAlgebra ℚ ℚ) (hu : F.π (loops F u) ∈ Subring.center A₀)
    (hw : F.π (loops F w) ∈ Subring.center A₀) :
    F.poissonBracket ⟨_, hu⟩ ⟨_, hw⟩ = F.π (algebraMap ℚ A ((residuePairing ℚ).tmul b u w)) :=
  hayashiBracket_eq F.toFlatDeformation _ _ rfl rfl (by
    rw [loops_lie F, residue_c_zero, map_zero, add_zero]
    exact add_eq_right.2 ((congrArg (loops F) (loop_lie_rat u w)).trans (map_zero _)))

/-- Non-instance: a commutative nonzero algebra is a `b`-family over `𝔤 = ℚ` only if
`Res b(du, w) = 0` for all `u, w` (the `h`-twist is seen by the commutators). -/
theorem twistedFamily_commutative {A A₀ : Type*} [CommRing A] [Nontrivial A] [Algebra ℚ A]
    [Ring A₀] {b : LinearMap.BilinForm ℚ ℚ} (F : LieAlgebra.TwistedEnvelopingFamily ℚ ℚ b A A₀)
    (u w : LieAlgebra.formalLoopAlgebra ℚ ℚ) : (residuePairing ℚ).tmul b u w = 0 := by
  have h := loops_lie F u w
  rw [mul_comm (loops F u), sub_self, residue_c_zero, map_zero, add_zero] at h
  have h2 : F.h * algebraMap ℚ A ((residuePairing ℚ).tmul b u w) = 0 :=
    (add_eq_right.2 ((congrArg (loops F) (loop_lie_rat u w)).trans (map_zero _))).symm.trans h.symm
  have h0 := F.h_mul_eq_zero _ h2
  exact (algebraMap ℚ A).injective (by rw [h0, map_zero])

/-- The twist of the relation alternates, as the derivative is part of `residuePairing`: for
`u = (t⁻¹ + 1) ⊗ x`, say, `Res b(du, u)` is `0` and not `2 b(x, x)`. -/
theorem residue_self {k : Type*} [Field k] [CharZero k] {g : Type*} [LieRing g] [LieAlgebra k g]
    {b : LinearMap.BilinForm k g} (hb : b.lieInvariant g) (hs : b.IsSymm)
    (u : LieAlgebra.formalLoopAlgebra k g) : (residuePairing k).tmul b u u = 0 :=
  (TrivialLieModule.equiv k (LieAlgebra.formalLoopAlgebra k g) k).symm.injective
    ((LieModule.Cohomology.mem_twoCochain_iff.1
      (LieAlgebra.kacMoodyCocycle k g b hb hs).val.2 u).trans (map_zero _).symm)

lemma residuePairing_monomials {k : Type*} [Field k] (m n : ℤ) :
    residuePairing k (HahnSeries.single m (1 : k)) (HahnSeries.single n 1) =
      if m + n = 0 then (m : k) else 0 := by
  have hE : eulerDerivation k (HahnSeries.single m (1 : k)) = HahnSeries.single m (m : k) := by
    ext i
    change (i : k) * (HahnSeries.single m (1 : k)).coeff i = _
    by_cases hi : i = m <;> simp [hi]
  change (eulerDerivation k (HahnSeries.single m (1 : k)) * HahnSeries.single n 1).coeff 0 = _
  rw [hE, HahnSeries.single_mul_single, mul_one, HahnSeries.coeff_single]
  simp only [eq_comm]

/-- Values: the relation on monomials is that of an affine Lie algebra,
`[x t^m, y t^n] = [x, y] t^(m+n) + m δ_(m+n,0) (c(x, y) + h b(x, y))`. -/
theorem φ_lie_monomials {k : Type*} [Field k] [CharZero k] {g : Type*} [LieRing g]
    [LieAlgebra k g] [FiniteDimensional k g] {b : LinearMap.BilinForm k g} {A A₀ : Type*} [Ring A]
    [Algebra k A] [Ring A₀] (F : LieAlgebra.TwistedEnvelopingFamily k g b A A₀) (m n : ℤ)
    (x y : g) :
    loops F (HahnSeries.single m (1 : k) ⊗ₜ[k] x) * loops F (HahnSeries.single n (1 : k) ⊗ₜ[k] y) -
        loops F (HahnSeries.single n (1 : k) ⊗ₜ[k] y) * loops F (HahnSeries.single m (1 : k) ⊗ₜ[k] x) =
      loops F (HahnSeries.single (m + n) (1 : k) ⊗ₜ[k] ⁅x, y⁆) +
        if m + n = 0 then (m : k) • (algebraMap k A (LieAlgebra.kacMoodyForm k g x y) +
          F.h * algebraMap k A (b x y)) else 0 := by
  rw [loops_lie F, LieAlgebra.ExtendScalars.bracket_tmul, HahnSeries.single_mul_single, mul_one,
    LinearMap.BilinForm.tmul, LinearMap.BilinForm.tmul, LinearMap.BilinForm.tensorDistrib_tmul,
    LinearMap.BilinForm.tensorDistrib_tmul, residuePairing_monomials, add_assoc]
  congr 1
  split_ifs
  · rw [smul_eq_mul, smul_eq_mul, mul_comm _ (m : k), mul_comm _ (m : k), map_mul, map_mul,
      smul_add, Algebra.smul_def, Algebra.smul_def, ← mul_assoc, ← mul_assoc,
      (F.h_mul_comm _)]
  · simp

/-- Characterisation (the `c`-term, any `𝔤`): in every `b`-family whose `A₀` is commutative,
`π φ(1 ⊗ [x, y]) = c(x, y)`, `c = -½ Tr(ad · ad)` the form (18): take `u = t⁻¹ ⊗ x`,
`w = t ⊗ y` in the relation, where `Res(t d(t⁻¹)) = -1` and the `h`-term dies under `π`. -/
theorem pi_phi_one_lie {k : Type*} [Field k] [CharZero k] {g : Type*} [LieRing g]
    [LieAlgebra k g] [FiniteDimensional k g] {b : LinearMap.BilinForm k g} {A A₀ : Type*} [Ring A]
    [Algebra k A] [CommRing A₀] (F : LieAlgebra.TwistedEnvelopingFamily k g b A A₀) (x y : g) :
    F.π (loops F ((1 : LaurentSeries k) ⊗ₜ[k] ⁅x, y⁆)) =
      F.π (algebraMap k A (LieAlgebra.kacMoodyForm k g x y)) := by
  have hπh : F.π F.h = 0 := (F.π_eq_zero_iff F.h).2 ⟨1, (mul_one _).symm⟩
  have h := congrArg F.π (loops_lie F (HahnSeries.single (-1) (1 : k) ⊗ₜ[k] x)
    (HahnSeries.single 1 (1 : k) ⊗ₜ[k] y))
  have hres : residuePairing k (HahnSeries.single (-1) (1 : k)) (HahnSeries.single 1 1) = -1 := by
    simpa using residuePairing_monomials (k := k) (-1) 1
  rw [map_sub, map_mul, map_mul, mul_comm (F.π (loops F _)), sub_self, map_add, map_add, map_mul,
    hπh, zero_mul, add_zero, LieAlgebra.ExtendScalars.bracket_tmul, HahnSeries.single_mul_single,
    LinearMap.BilinForm.tmul, LinearMap.BilinForm.tensorDistrib_tmul, hres] at h
  norm_num [HahnSeries.single_zero_one] at h
  linear_combination -h

/-- Characterisation (antisymmetry, every family): for every finite-dimensional `𝔤` over a field of
characteristic zero, every invariant symmetric `b` and every `b`-family,
`{z, z'}_b = -{z', z}_b` on the centre of `A₀`. -/
theorem poissonBracket_antisymm {k : Type*} [Field k] [CharZero k] {g : Type*} [LieRing g]
    [LieAlgebra k g] [FiniteDimensional k g] {b : LinearMap.BilinForm k g} {A A₀ : Type*}
    [Ring A] [Algebra k A] [Ring A₀] (F : LieAlgebra.TwistedEnvelopingFamily k g b A A₀)
    (z z' : Subring.center A₀) : F.poissonBracket z z' = -F.poissonBracket z' z := by
  have hz : F.π (Function.surjInv F.π_surjective (z : A₀)) = z := Function.surjInv_eq _ _
  have ha : F.π (Function.surjInv F.π_surjective (z' : A₀)) = z' := Function.surjInv_eq _ _
  obtain ⟨w, hw⟩ := (F.π_eq_zero_iff (Function.surjInv F.π_surjective (z : A₀) *
      Function.surjInv F.π_surjective (z' : A₀) - Function.surjInv F.π_surjective (z' : A₀) *
      Function.surjInv F.π_surjective (z : A₀))).1
    (by rw [map_sub, map_mul, map_mul, hz, ha, Subring.mem_center_iff.1 z'.2, sub_self])
  have h1 := hayashiBracket_eq F.toFlatDeformation z z' hz ha hw
  have h2 := hayashiBracket_eq F.toFlatDeformation z' z ha hz (w := -w)
    (by rw [mul_neg, ← hw, neg_sub])
  change F.hayashiBracket z z' = -F.hayashiBracket z' z
  rw [h1, h2, map_neg, neg_neg]

end SatakeNormalizationSanity
