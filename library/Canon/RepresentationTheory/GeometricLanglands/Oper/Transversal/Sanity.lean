import Canon.RepresentationTheory.GeometricLanglands.Oper.Transversal
import Mathlib.LinearAlgebra.LinearIndependent.Lemmas
import Mathlib.LinearAlgebra.Matrix.Notation
import Mathlib.Tactic.FinCases
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Positivity

open LieAlgebra LieAlgebra.SpecialLinear RootPairing

attribute [local instance 100] LieRing.ofAssociativeRing

noncomputable section

namespace TransversalSanity

/-- The standard pairing on `ℤ²`. -/
def dot2 : ℤ × ℤ →ₗ[ℤ] ℤ × ℤ →ₗ[ℤ] ℤ :=
  LinearMap.mk₂ ℤ (fun x y => x.1 * y.1 + x.2 * y.2)
    (fun _ _ _ => by simp only [Prod.fst_add, Prod.snd_add]; ring)
    (fun _ _ _ => by simp only [Prod.smul_fst, Prod.smul_snd, smul_eq_mul]; ring)
    (fun _ _ _ => by simp only [Prod.fst_add, Prod.snd_add]; ring)
    (fun _ _ _ => by simp only [Prod.smul_fst, Prod.smul_snd, smul_eq_mul]; ring)

@[simp] lemma dot2_apply (x y : ℤ × ℤ) : dot2 x y = x.1 * y.1 + x.2 * y.2 := rfl

lemma dot2_bijective : Function.Bijective dot2 := by
  refine ⟨fun x y h => ?_, fun f => ⟨(f (1, 0), f (0, 1)), ?_⟩⟩
  · have h1 := LinearMap.congr_fun h (1, 0)
    have h2 := LinearMap.congr_fun h (0, 1)
    simp at h1 h2
    exact Prod.ext h1 h2
  · ext <;> simp

/-- The standard pairing on `ℤ²` is perfect. -/
instance dot2PerfPair : dot2.IsPerfPair where
  bijective_left := dot2_bijective
  bijective_right := by
    have : dot2.flip = dot2 := LinearMap.ext fun x => LinearMap.ext fun y => by
      simp only [LinearMap.flip_apply, dot2_apply]; ring
    rw [this]; exact dot2_bijective

/-- The standard pairing on `ℤ³`. -/
def dot3 : ℤ × ℤ × ℤ →ₗ[ℤ] ℤ × ℤ × ℤ →ₗ[ℤ] ℤ :=
  LinearMap.mk₂ ℤ (fun x y => x.1 * y.1 + x.2.1 * y.2.1 + x.2.2 * y.2.2)
    (fun _ _ _ => by simp only [Prod.fst_add, Prod.snd_add]; ring)
    (fun _ _ _ => by simp only [Prod.smul_fst, Prod.smul_snd, smul_eq_mul]; ring)
    (fun _ _ _ => by simp only [Prod.fst_add, Prod.snd_add]; ring)
    (fun _ _ _ => by simp only [Prod.smul_fst, Prod.smul_snd, smul_eq_mul]; ring)

@[simp] lemma dot3_apply (x y : ℤ × ℤ × ℤ) :
    dot3 x y = x.1 * y.1 + x.2.1 * y.2.1 + x.2.2 * y.2.2 := rfl

lemma dot3_bijective : Function.Bijective dot3 := by
  refine ⟨fun x y h => ?_, fun f => ⟨(f (1, 0), f (0, 1, 0), f (0, 0, 1)), ?_⟩⟩
  · have h1 := LinearMap.congr_fun h (1, 0, 0)
    have h2 := LinearMap.congr_fun h (0, 1, 0)
    have h3 := LinearMap.congr_fun h (0, 0, 1)
    simp at h1 h2 h3
    exact Prod.ext h1 (Prod.ext h2 h3)
  · ext <;> simp

/-- The standard pairing on `ℤ³` is perfect. -/
instance dot3PerfPair : dot3.IsPerfPair where
  bijective_left := dot3_bijective
  bijective_right := by
    have : dot3.flip = dot3 := LinearMap.ext fun x => LinearMap.ext fun y => by
      simp only [LinearMap.flip_apply, dot3_apply]; ring
    rw [this]; exact dot3_bijective

/-- Roots (= coroots) of `GL₃` in `X^*(T) = ℤ³`: `e₁ - e₂, e₂ - e₃, e₁ - e₃` and their negatives. -/
def gl3Root : Fin 6 ↪ ℤ × ℤ × ℤ :=
  ⟨![(1, -1, 0), (0, 1, -1), (1, 0, -1), (-1, 1, 0), (0, -1, 1), (-1, 0, 1)], by decide⟩

/-- The reflections of `GL₃` (the transpositions of `S₃`) as permutations of the six roots. -/
def gl3Perm : Fin 6 → Equiv.Perm (Fin 6) :=
  ![Equiv.swap 0 3 * Equiv.swap 1 2 * Equiv.swap 4 5,
    Equiv.swap 1 4 * Equiv.swap 0 2 * Equiv.swap 3 5,
    Equiv.swap 2 5 * Equiv.swap 0 4 * Equiv.swap 1 3,
    Equiv.swap 0 3 * Equiv.swap 1 2 * Equiv.swap 4 5,
    Equiv.swap 1 4 * Equiv.swap 0 2 * Equiv.swap 3 5,
    Equiv.swap 2 5 * Equiv.swap 0 4 * Equiv.swap 1 3]

/-- The root datum of `GL₃`: `X = Y = ℤ³` with the standard pairing. -/
def gl3 : RootPairing (Fin 6) ℤ (ℤ × ℤ × ℤ) (ℤ × ℤ × ℤ) where
  toLinearMap := dot3
  root := gl3Root
  coroot := gl3Root
  root_coroot_two i := by fin_cases i <;> decide
  reflectionPerm := gl3Perm
  reflectionPerm_root i j := by fin_cases i <;> fin_cases j <;> decide
  reflectionPerm_coroot i j := by fin_cases i <;> fin_cases j <;> decide

lemma gl3_root_mem_closure {s : Set (ℤ × ℤ × ℤ)} (h0 : gl3.root 0 ∈ AddSubmonoid.closure s)
    (h1 : gl3.root 1 ∈ AddSubmonoid.closure s) (i : Fin 6) :
    gl3.root i ∈ AddSubmonoid.closure s ∨ -gl3.root i ∈ AddSubmonoid.closure s := by
  have h2 : gl3.root 2 = gl3.root 0 + gl3.root 1 := by decide
  have h3 : -gl3.root 3 = gl3.root 0 := by decide
  have h4 : -gl3.root 4 = gl3.root 1 := by decide
  have h5 : -gl3.root 5 = gl3.root 0 + gl3.root 1 := by decide
  fin_cases i
  · exact Or.inl h0
  · exact Or.inl h1
  · exact Or.inl (h2 ▸ add_mem h0 h1)
  · exact Or.inr (h3 ▸ h0)
  · exact Or.inr (h4 ▸ h1)
  · exact Or.inr (h5 ▸ add_mem h0 h1)

/-- The base `{e₁ - e₂, e₂ - e₃}` of `GL₃` (upper-triangular Borel). -/
def gl3Base : gl3.Base where
  support := {0, 1}
  linearIndepOn_root := by
    rw [Finset.coe_insert, Finset.coe_singleton, LinearIndepOn.pair_iff _ (by decide)]
    intro c d h
    simp [gl3, gl3Root] at h
    omega
  linearIndepOn_coroot := by
    rw [Finset.coe_insert, Finset.coe_singleton, LinearIndepOn.pair_iff _ (by decide)]
    intro c d h
    simp [gl3, gl3Root] at h
    omega
  root_mem_or_neg_mem := gl3_root_mem_closure
    (AddSubmonoid.subset_closure ⟨0, by simp, rfl⟩)
    (AddSubmonoid.subset_closure ⟨1, by simp, rfl⟩)
  coroot_mem_or_neg_mem := gl3_root_mem_closure
    (AddSubmonoid.subset_closure ⟨0, by simp, rfl⟩)
    (AddSubmonoid.subset_closure ⟨1, by simp, rfl⟩)

/-- The root datum of the split torus `𝔾_m²`: `X = Y = ℤ²`, no roots. -/
def torus2 : RootPairing Empty ℤ (ℤ × ℤ) (ℤ × ℤ) where
  toLinearMap := dot2
  root := ⟨isEmptyElim, fun a => isEmptyElim a⟩
  coroot := ⟨isEmptyElim, fun a => isEmptyElim a⟩
  root_coroot_two := isEmptyElim
  reflectionPerm := isEmptyElim
  reflectionPerm_root := isEmptyElim
  reflectionPerm_coroot := isEmptyElim

/-- The empty base of `𝔾_m²`. -/
def torus2Base : torus2.Base where
  support := ∅
  linearIndepOn_root := by simp
  linearIndepOn_coroot := by simp
  root_mem_or_neg_mem := isEmptyElim
  coroot_mem_or_neg_mem := isEmptyElim

/-- Roots `±(2, 0), ±(0, 2)` of `SL₂ × SL₂` in `ℤ²`. -/
def a1a1Root : Fin 4 ↪ ℤ × ℤ :=
  ⟨![(2, 0), (0, 2), (-2, 0), (0, -2)], by decide⟩

/-- Coroots `±(1, 0), ±(0, 1)` of `SL₂ × SL₂` in `ℤ²`. -/
def a1a1Coroot : Fin 4 ↪ ℤ × ℤ :=
  ⟨![(1, 0), (0, 1), (-1, 0), (0, -1)], by decide⟩

/-- The reducible root datum `A₁ × A₁` of `SL₂ × SL₂`. -/
def a1a1 : RootPairing (Fin 4) ℤ (ℤ × ℤ) (ℤ × ℤ) where
  toLinearMap := dot2
  root := a1a1Root
  coroot := a1a1Coroot
  root_coroot_two i := by fin_cases i <;> decide
  reflectionPerm := ![Equiv.swap 0 2, Equiv.swap 1 3, Equiv.swap 0 2, Equiv.swap 1 3]
  reflectionPerm_root i j := by fin_cases i <;> fin_cases j <;> decide
  reflectionPerm_coroot i j := by fin_cases i <;> fin_cases j <;> decide

/-- The base `{(2, 0), (0, 2)}` of `A₁ × A₁`. -/
def a1a1Base : a1a1.Base where
  support := {0, 1}
  linearIndepOn_root := by
    rw [Finset.coe_insert, Finset.coe_singleton, LinearIndepOn.pair_iff _ (by decide)]
    intro c d h
    simp [a1a1, a1a1Root] at h
    omega
  linearIndepOn_coroot := by
    rw [Finset.coe_insert, Finset.coe_singleton, LinearIndepOn.pair_iff _ (by decide)]
    intro c d h
    simp [a1a1, a1a1Coroot] at h
    omega
  root_mem_or_neg_mem i := by
    fin_cases i
    · exact Or.inl (AddSubmonoid.subset_closure ⟨0, by simp, by decide⟩)
    · exact Or.inl (AddSubmonoid.subset_closure ⟨1, by simp, by decide⟩)
    · exact Or.inr (AddSubmonoid.subset_closure ⟨0, by simp, by decide⟩)
    · exact Or.inr (AddSubmonoid.subset_closure ⟨1, by simp, by decide⟩)
  coroot_mem_or_neg_mem i := by
    fin_cases i
    · exact Or.inl (AddSubmonoid.subset_closure ⟨0, by simp, by decide⟩)
    · exact Or.inl (AddSubmonoid.subset_closure ⟨1, by simp, by decide⟩)
    · exact Or.inr (AddSubmonoid.subset_closure ⟨0, by simp, by decide⟩)
    · exact Or.inr (AddSubmonoid.subset_closure ⟨1, by simp, by decide⟩)

lemma height_eq_of_pair {n : ℕ} {M N : Type*} [AddCommGroup M] [Module ℤ M] [AddCommGroup N]
    [Module ℤ N] {P : RootPairing (Fin (n + 2)) ℤ M N} (b : P.Base) (hb : b.support = {0, 1})
    {i : Fin (n + 2)} (c d : ℤ) (h : P.root i = c • P.root 0 + d • P.root 1) :
    b.height i = c + d := by
  rw [Base.height_eq_sum (f := fun j => if j = 0 then c else if j = 1 then d else 0)]
  · rw [hb, Finset.sum_pair (by simp)]; simp
  · rw [hb, Finset.sum_pair (by simp)]; simpa using h

lemma height_neg {ι M N : Type*} [AddCommGroup M] [Module ℤ M] [AddCommGroup N] [Module ℤ N]
    {P : RootPairing ι ℤ M N} (b : P.Base) {i j : ι} (h : P.root j = -P.root i) :
    b.height j = -b.height i := by
  obtain ⟨f, -, -, hf⟩ := b.exists_root_eq_sum_int i
  have hj : P.root j = ∑ l ∈ b.support, (-f) l • P.root l := by
    rw [h, hf]; simp [Finset.sum_neg_distrib]
  rw [Base.height_eq_sum hf, Base.height_eq_sum hj]; simp [Finset.sum_neg_distrib]

lemma gl3_height (i : Fin 6) : gl3Base.height i = ![1, 1, 2, -1, -1, -2] i := by
  fin_cases i
  · exact (height_eq_of_pair gl3Base rfl 1 0 (by decide)).trans (by decide)
  · exact (height_eq_of_pair gl3Base rfl 0 1 (by decide)).trans (by decide)
  · exact (height_eq_of_pair gl3Base rfl 1 1 (by decide)).trans (by decide)
  · exact (height_eq_of_pair gl3Base rfl (-1) 0 (by decide)).trans (by decide)
  · exact (height_eq_of_pair gl3Base rfl 0 (-1) (by decide)).trans (by decide)
  · exact (height_eq_of_pair gl3Base rfl (-1) (-1) (by decide)).trans (by decide)

lemma a1a1_height (i : Fin 4) : a1a1Base.height i = ![1, 1, -1, -1] i := by
  fin_cases i
  · exact (height_eq_of_pair a1a1Base rfl 1 0 (by decide)).trans (by decide)
  · exact (height_eq_of_pair a1a1Base rfl 0 1 (by decide)).trans (by decide)
  · exact (height_eq_of_pair a1a1Base rfl (-1) 0 (by decide)).trans (by decide)
  · exact (height_eq_of_pair a1a1Base rfl 0 (-1) (by decide)).trans (by decide)

/-- `𝔰𝔩₂(ℚ)`. -/
abbrev 𝔰 : Type := ↥(sl (Fin 2) ℚ)

/-- The traceless matrix `[[a, b], [c, -a]]`. -/
def mk2 (a b c : ℚ) : 𝔰 :=
  ⟨!![a, b; c, -a], (by rw [Matrix.trace_fin_two]; simp : Matrix.trace !![a, b; c, -a] = 0)⟩

@[simp] lemma mk2_val (a b c : ℚ) : (mk2 a b c).1 = !![a, b; c, -a] := rfl

lemma tr11 (x : 𝔰) : x.1 1 1 = -x.1 0 0 := by
  have h : Matrix.trace x.1 = 0 := x.2
  rw [Matrix.trace_fin_two] at h
  linarith

lemma sl2_eq_iff (x y : 𝔰) :
    x = y ↔ x.1 0 0 = y.1 0 0 ∧ x.1 0 1 = y.1 0 1 ∧ x.1 1 0 = y.1 1 0 := by
  constructor
  · rintro rfl; exact ⟨rfl, rfl, rfl⟩
  · rintro ⟨h0, h1, h2⟩
    apply Subtype.ext
    ext a b
    fin_cases a <;> fin_cases b
    · exact h0
    · exact h1
    · exact h2
    · simp only [Fin.mk_one, Fin.isValue]
      rw [tr11 x, tr11 y, h0]

lemma exists_mk2 (x : 𝔰) : ∃ a b c, x = mk2 a b c :=
  ⟨x.1 0 0, x.1 0 1, x.1 1 0, by rw [sl2_eq_iff]; simp⟩

lemma mk2_inj {a b c a' b' c' : ℚ} : mk2 a b c = mk2 a' b' c' ↔ a = a' ∧ b = b' ∧ c = c' := by
  rw [sl2_eq_iff]; simp

lemma smul_mk2 (t a b c : ℚ) : t • mk2 a b c = mk2 (t * a) (t * b) (t * c) := by
  rw [sl2_eq_iff]; exact ⟨rfl, rfl, rfl⟩

lemma add_mk2 (a b c a' b' c' : ℚ) : mk2 a b c + mk2 a' b' c' = mk2 (a + a') (b + b') (c + c') := by
  rw [sl2_eq_iff]; exact ⟨rfl, rfl, rfl⟩

lemma neg_mk2 (a b c : ℚ) : -mk2 a b c = mk2 (-a) (-b) (-c) := by
  rw [sl2_eq_iff]; exact ⟨rfl, rfl, rfl⟩

lemma zero_eq_mk2 : (0 : 𝔰) = mk2 0 0 0 := by
  rw [sl2_eq_iff]; exact ⟨rfl, rfl, rfl⟩

lemma lie_mk2 (a b c a' b' c' : ℚ) :
    ⁅mk2 a b c, mk2 a' b' c'⁆ =
      mk2 (b * c' - b' * c) (2 * (a * b' - a' * b)) (2 * (c * a' - c' * a)) := by
  rw [sl2_eq_iff]
  refine ⟨?_, ?_, ?_⟩ <;> simp [Ring.lie_def] <;> ring

/-- `E`. -/
def sE : 𝔰 := mk2 0 1 0
/-- `F`. -/
def sF : 𝔰 := mk2 0 0 1
/-- `H`. -/
def sH : 𝔰 := mk2 1 0 0
/-- `ρ̌ = H/2`. -/
def sRho : 𝔰 := mk2 (1 / 2) 0 0

lemma mem_eig (μ a b c : ℚ) :
    mk2 a b c ∈ Module.End.eigenspace (ad ℚ 𝔰 sRho) μ ↔ μ * a = 0 ∧ b = μ * b ∧ -c = μ * c := by
  rw [Module.End.mem_eigenspace_iff, LieAlgebra.ad_apply, show sRho = mk2 (1 / 2) 0 0 from rfl,
    lie_mk2, smul_mk2, mk2_inj]
  constructor <;> rintro ⟨h0, h1, h2⟩ <;> refine ⟨?_, ?_, ?_⟩ <;> linarith

lemma eig_zero : Module.End.eigenspace (ad ℚ 𝔰 sRho) 0 = ℚ ∙ sH := by
  ext x
  obtain ⟨a, b, c, rfl⟩ := exists_mk2 x
  rw [mem_eig, Submodule.mem_span_singleton]
  constructor
  · rintro ⟨-, h1, h2⟩
    exact ⟨a, by rw [sH, smul_mk2, mk2_inj]; exact ⟨by ring, by linarith, by linarith⟩⟩
  · rintro ⟨t, ht⟩
    rw [sH, smul_mk2, mk2_inj] at ht
    obtain ⟨rfl, rfl, rfl⟩ := ht
    exact ⟨by ring, by ring, by ring⟩

lemma eig_one : Module.End.eigenspace (ad ℚ 𝔰 sRho) 1 = ℚ ∙ sE := by
  ext x
  obtain ⟨a, b, c, rfl⟩ := exists_mk2 x
  rw [mem_eig, Submodule.mem_span_singleton]
  constructor
  · rintro ⟨h0, -, h2⟩
    exact ⟨b, by rw [sE, smul_mk2, mk2_inj]; exact ⟨by linarith, by ring, by linarith⟩⟩
  · rintro ⟨t, ht⟩
    rw [sE, smul_mk2, mk2_inj] at ht
    obtain ⟨rfl, rfl, rfl⟩ := ht
    exact ⟨by ring, by ring, by ring⟩

lemma eig_big (μ : ℚ) (h0 : μ ≠ 0) (h1 : μ ≠ 1) (h2 : μ ≠ -1) :
    Module.End.eigenspace (ad ℚ 𝔰 sRho) μ = ⊥ := by
  rw [eq_bot_iff]
  intro x hx
  obtain ⟨a, b, c, rfl⟩ := exists_mk2 x
  rw [mem_eig] at hx
  obtain ⟨e0, e1, e2⟩ := hx
  have hb : (μ - 1) * b = 0 := by linarith
  have hc : (μ + 1) * c = 0 := by linarith
  rw [Submodule.mem_bot, zero_eq_mk2, mk2_inj]
  exact ⟨(mul_eq_zero.1 e0).resolve_left h0, (mul_eq_zero.1 hb).resolve_left (sub_ne_zero.2 h1),
    (mul_eq_zero.1 hc).resolve_left fun h => h2 (by linarith)⟩

lemma map_adF : (ℚ ∙ sE).map (ad ℚ 𝔰 sF) = ℚ ∙ sH := by
  ext x
  constructor
  · intro hx
    obtain ⟨y, hy, rfl⟩ := Submodule.mem_map.1 hx
    obtain ⟨t, rfl⟩ := Submodule.mem_span_singleton.1 hy
    refine Submodule.mem_span_singleton.2 ⟨-t, ?_⟩
    rw [LieAlgebra.ad_apply, sF, sE, sH, smul_mk2, smul_mk2, lie_mk2, mk2_inj]
    exact ⟨by ring, by ring, by ring⟩
  · intro hx
    obtain ⟨t, rfl⟩ := Submodule.mem_span_singleton.1 hx
    refine Submodule.mem_map.2
      ⟨(-t) • sE, Submodule.smul_mem _ _ (Submodule.mem_span_singleton_self _), ?_⟩
    rw [LieAlgebra.ad_apply, sF, sE, sH, smul_mk2, smul_mk2, lie_mk2, mk2_inj]
    exact ⟨by ring, by ring, by ring⟩

lemma sH_ne_zero : sH ≠ 0 := by
  rw [Ne, sH, zero_eq_mk2, mk2_inj]; norm_num

lemma sE_ne_zero : sE ≠ 0 := by
  rw [Ne, sE, zero_eq_mk2, mk2_inj]; norm_num

lemma lie_sE_sF : ⁅sE, sF⁆ = sH := by
  rw [sE, sF, sH, lie_mk2, mk2_inj]; exact ⟨by ring, by ring, by ring⟩

lemma lie_sH_sE : ⁅sH, sE⁆ = (2 : ℤ) • sE := by
  rw [sH, sE, lie_mk2, ← Int.cast_smul_eq_zsmul ℚ, smul_mk2, mk2_inj]
  exact ⟨by norm_num, by norm_num, by norm_num⟩

lemma lie_sH_sF : ⁅sH, sF⁆ = -((2 : ℤ) • sF) := by
  rw [sH, sF, lie_mk2, ← Int.cast_smul_eq_zsmul ℚ, smul_mk2, neg_mk2, mk2_inj]
  exact ⟨by norm_num, by norm_num, by norm_num⟩

lemma lieSpan_sE_sF : LieSubalgebra.lieSpan ℚ 𝔰
    (Set.range (fun _ : Fin 1 => sE) ∪ Set.range (fun _ : Fin 1 => sF)) = ⊤ := by
  rw [eq_top_iff]
  rintro x -
  obtain ⟨a, b, c, rfl⟩ := exists_mk2 x
  have hE : sE ∈ LieSubalgebra.lieSpan ℚ 𝔰
      (Set.range (fun _ : Fin 1 => sE) ∪ Set.range (fun _ : Fin 1 => sF)) :=
    LieSubalgebra.subset_lieSpan (Or.inl ⟨0, rfl⟩)
  have hF : sF ∈ LieSubalgebra.lieSpan ℚ 𝔰
      (Set.range (fun _ : Fin 1 => sE) ∪ Set.range (fun _ : Fin 1 => sF)) :=
    LieSubalgebra.subset_lieSpan (Or.inr ⟨0, rfl⟩)
  have hx : mk2 a b c = a • ⁅sE, sF⁆ + b • sE + c • sF := by
    rw [sE, sF, lie_mk2, smul_mk2, smul_mk2, smul_mk2, add_mk2, add_mk2, mk2_inj]
    exact ⟨by ring, by ring, by ring⟩
  rw [hx]
  exact add_mem (add_mem (SMulMemClass.smul_mem a (LieSubalgebra.lie_mem _ hE hF))
    (SMulMemClass.smul_mem b hE)) (SMulMemClass.smul_mem c hF)

/-- The Cartan subalgebra `𝔥 = ℚH` of `𝔰𝔩₂(ℚ)`. -/
def sCartan : LieSubalgebra ℚ 𝔰 :=
  LieSubalgebra.lieSpan ℚ 𝔰 (Set.range fun _ : Fin 1 => sH)

/-- The basis `h = H`, `e = E`, `f = F` of `𝔰𝔩₂(ℚ)`, Cartan matrix `(2)`. -/
def sl2Basis : LieAlgebra.Basis (Fin 1) sCartan where
  A := !![2]
  h _ := sH
  e _ := sE
  f _ := sF
  cartan_eq_lieSpan := rfl
  span_ef := lieSpan_sE_sF
  linInd := linearIndependent_unique_iff.2 sH_ne_zero
  nondegen := by rw [Matrix.nondegenerate_iff_det_ne_zero]; simp
  sl2 _ := ⟨sH_ne_zero, lie_sE_sF, by rw [lie_sH_sE]; rfl, by rw [lie_sH_sF]; rfl⟩
  lie_h_h _ _ := lie_self sH
  lie_h_e i j := by fin_cases i; fin_cases j; exact lie_sH_sE
  lie_h_f i j := by fin_cases i; fin_cases j; simpa [neg_smul] using lie_sH_sF
  lie_e_f_ne i j h := absurd (Subsingleton.elim i j) h

/-- The principal gradation of `𝔰𝔩₂(ℚ)`: the basis `(H, E, F)` and `ρ̌ = H/2`. -/
def sl2Grading : PrincipalGrading ℚ 𝔰 (Fin 1) sCartan where
  toBasis := sl2Basis
  rhoCheck := sRho
  rhoCheck_mem := by
    have h : sRho = (1 / 2 : ℚ) • sH := by
      rw [sRho, sH, smul_mk2, mk2_inj]; exact ⟨by ring, by ring, by ring⟩
    rw [h]
    exact sCartan.smul_mem _ (LieSubalgebra.subset_lieSpan ⟨0, rfl⟩)
  lie_rhoCheck_e _ := by
    show ⁅sRho, sE⁆ = sE
    rw [sRho, sE, lie_mk2, mk2_inj]; exact ⟨by ring, by ring, by ring⟩
  lie_rhoCheck_f _ := by
    show ⁅sRho, sF⁆ = -sF
    rw [sRho, sF, lie_mk2, neg_mk2, mk2_inj]; exact ⟨by ring, by ring, by ring⟩

/-- In `𝔰𝔩₂(ℚ)` the centraliser of `x ≠ 0` is the line `ℚx`. -/
lemma eq_smul_of_lie_eq_zero {x y : 𝔰} (hx : x ≠ 0) (h : ⁅x, y⁆ = 0) : ∃ t : ℚ, y = t • x := by
  obtain ⟨a, b, c, rfl⟩ := exists_mk2 x
  obtain ⟨a', b', c', rfl⟩ := exists_mk2 y
  rw [lie_mk2, zero_eq_mk2, mk2_inj] at h
  obtain ⟨h1, h2, h3⟩ := h
  by_cases ha : a = 0
  · by_cases hb : b = 0
    · have hc : c ≠ 0 := fun hc => hx (by rw [ha, hb, hc, zero_eq_mk2])
      subst ha hb
      refine ⟨c' / c, ?_⟩
      rw [smul_mk2, mk2_inj]
      refine ⟨?_, ?_, ?_⟩
      · have : c * a' = 0 := by linarith
        simpa [hc] using this
      · have : b' * c = 0 := by linarith
        simpa [hc] using this
      · field_simp
    · subst ha
      refine ⟨b' / b, ?_⟩
      rw [smul_mk2, mk2_inj]
      refine ⟨?_, ?_, ?_⟩
      · have : a' * b = 0 := by linarith
        simpa [hb] using this
      · field_simp
      · field_simp; linarith
  · refine ⟨a' / a, ?_⟩
    rw [smul_mk2, mk2_inj]
    refine ⟨?_, ?_, ?_⟩
    · field_simp
    · field_simp; linarith
    · field_simp; linarith

/-- In `𝔰𝔩₂` every choice of transversal subspaces has `V_0 = 0` (`0` is not an
exponent): `[p_{-1}, 𝔟_1] = [F, ℚE] = 𝔥 = 𝔟_0`.
Catalogue: rt-con-element-p-1-transversal-subspaces-v-i-principal-gradation. -/
theorem sl2_transversal_V_zero (T : sl2Grading.Transversal) : T.V 0 = ⊥ := by
  have hp : ∀ i : ℤ, sl2Grading.piece i = Module.End.eigenspace (ad ℚ 𝔰 sRho) (i : ℚ) :=
    fun _ => rfl
  have hq : sl2Grading.pMinusOne = sF := by
    show ∑ _ : Fin 1, sF = sF
    simp
  have e1 : ((((0 : ℕ) : ℤ) + 1 : ℤ) : ℚ) = 1 := by norm_num
  have e0 : (((0 : ℕ) : ℤ) : ℚ) = 0 := by norm_num
  have h0 := T.sup_eq 0
  have hd := T.disjoint 0
  rw [hp, hp, e1, e0, hq, eig_one, eig_zero, map_adF] at h0
  rw [hp, e1, hq, eig_one, map_adF] at hd
  exact hd.symm.eq_bot_of_le (le_sup_right.trans h0.le)

/-- In `𝔰𝔩₂` every choice has `V_1 = 𝔟_1 = ℚE` (the exponent `1` of multiplicity one),
since `𝔟_2 = 0`.
Catalogue: rt-con-element-p-1-transversal-subspaces-v-i-principal-gradation. -/
theorem sl2_transversal_V_one (T : sl2Grading.Transversal) : T.V 1 = ℚ ∙ sE := by
  have hp : ∀ i : ℤ, sl2Grading.piece i = Module.End.eigenspace (ad ℚ 𝔰 sRho) (i : ℚ) :=
    fun _ => rfl
  have e2 : ((((1 : ℕ) : ℤ) + 1 : ℤ) : ℚ) = 2 := by norm_num
  have e1 : (((1 : ℕ) : ℤ) : ℚ) = 1 := by norm_num
  have h1 := T.sup_eq 1
  rw [hp, hp, e2, e1, eig_big 2 (by norm_num) (by norm_num) (by norm_num), Submodule.map_bot,
    bot_sup_eq, eig_one] at h1
  exact h1

/-- Characterisation: in `𝔰𝔩₂` the transversal subspace is `V = ℚE = 𝔫`.
Catalogue: rt-con-element-p-1-transversal-subspaces-v-i-principal-gradation. -/
theorem sl2_transversal_total (T : sl2Grading.Transversal) : T.total = ℚ ∙ sE := by
  have hp : ∀ i : ℤ, sl2Grading.piece i = Module.End.eigenspace (ad ℚ 𝔰 sRho) (i : ℚ) :=
    fun _ => rfl
  unfold PrincipalGrading.Transversal.total
  apply le_antisymm
  · refine iSup_le fun i => ?_
    match i with
    | 0 => exact (sl2_transversal_V_zero T).le.trans bot_le
    | 1 => exact (sl2_transversal_V_one T).le
    | i + 2 =>
      have hle := le_sup_right.trans (T.sup_eq (i + 2)).le
      have e : (((i + 2 : ℕ) : ℤ) : ℚ) = (i : ℚ) + 2 := by push_cast; ring
      have hi : (0 : ℚ) ≤ i := Nat.cast_nonneg i
      rw [hp, e, eig_big _ (by positivity) (fun h => by linarith) (fun h => by linarith)] at hle
      exact hle.trans bot_le
  · rw [← sl2_transversal_V_one T]
    exact le_iSup T.V 1

/-- Non-instance: `𝔤𝔩₂(ℚ)` carries no principal gradation, because `±1`-eigenvectors of `ad ρ̌`
are commutators, so they generate at most `𝔰𝔩₂`.
Catalogue: rt-con-element-p-1-transversal-subspaces-v-i-principal-gradation. -/
theorem gl2_no_principalGrading {ι : Type} [Fintype ι]
    {H : LieSubalgebra ℚ (Matrix (Fin 2) (Fin 2) ℚ)}
    (P : PrincipalGrading ℚ (Matrix (Fin 2) (Fin 2) ℚ) ι H) : False := by
  have hsub : Set.range P.e ∪ Set.range P.f ⊆
      ((sl (Fin 2) ℚ : LieSubalgebra ℚ (Matrix (Fin 2) (Fin 2) ℚ)) : Set _) := by
    rintro _ (⟨i, rfl⟩ | ⟨i, rfl⟩)
    · show Matrix.trace (P.e i) = 0
      rw [← P.lie_rhoCheck_e i]
      simp
    · show Matrix.trace (P.f i) = 0
      have h : P.f i = -⁅P.rhoCheck, P.f i⁆ := by rw [P.lie_rhoCheck_f i, neg_neg]
      rw [h]
      simp
  have hle := (LieSubalgebra.lieSpan_le).2 hsub
  rw [P.span_ef] at hle
  have h1 : Matrix.trace (1 : Matrix (Fin 2) (Fin 2) ℚ) = 0 := hle (LieSubalgebra.mem_top _)
  rw [Matrix.trace_one] at h1
  norm_num at h1

/-- Over every principal gradation of `𝔰𝔩₂(ℚ)`, not only `sl2Grading`: for every basis
with its `ρ̌` and every choice of transversal subspaces, `V_0 = 0`. The Chevalley–Serre relation
`⁅e_i, f_j⁆ = 0` (`i ≠ j`) excludes `e = (E, E)`, `f = (F, -F)`, where `p_{-1} = 0` and
`V_0 = 𝔥` would be a choice: here `⁅p_{-1}, e_i⁆ = -h_i` spans `𝔟_0`.
Catalogue: rt-con-element-p-1-transversal-subspaces-v-i-principal-gradation. -/
theorem sl2_principalGrading_V_zero {ι : Type} [Fintype ι] {H : LieSubalgebra ℚ 𝔰}
    (P : PrincipalGrading ℚ 𝔰 ι H) (T : P.Transversal) : T.V 0 = ⊥ := by
  classical
  obtain ⟨i⟩ : Nonempty ι := by
    by_contra hne
    rw [not_nonempty_iff] at hne
    have hle : LieSubalgebra.lieSpan ℚ 𝔰 (Set.range P.e ∪ Set.range P.f) ≤ ⊥ := by
      rw [LieSubalgebra.lieSpan_le]; rintro _ (⟨j, -⟩ | ⟨j, -⟩) <;> exact isEmptyElim j
    rw [P.span_ef] at hle
    exact sE_ne_zero ((LieSubalgebra.mem_bot sE).1 (hle (LieSubalgebra.mem_top sE)))
  have ht := P.sl2 i
  have hcomm : ⁅P.h i, P.rhoCheck⁆ = 0 := by
    have := P.toBasis.isLieAbelian_cartan
    exact congrArg Subtype.val (trivial_lie_zero H H (P.toBasis.h' i) ⟨_, P.rhoCheck_mem⟩)
  obtain ⟨s, hs⟩ := eq_smul_of_lie_eq_zero ht.h_ne_zero hcomm
  have hρ : P.rhoCheck ≠ 0 := fun h0 => ht.e_ne_zero (by
    rw [← P.lie_rhoCheck_e i, h0, zero_lie])
  have hp : ⁅P.pMinusOne, P.e i⁆ = -P.h i := by
    rw [PrincipalGrading.pMinusOne, sum_lie, Finset.sum_eq_single i]
    · rw [← lie_skew, ht.lie_e_f]
    · intro j _ hj; rw [← lie_skew, P.lie_e_f_ne i j (Ne.symm hj), neg_zero]
    · intro h; exact absurd (Finset.mem_univ i) h
  have hle : P.piece ((0 : ℕ) : ℤ) ≤ (P.piece ((0 : ℕ) + 1 : ℤ)).map (ad ℚ 𝔰 P.pMinusOne) := by
    intro x hx
    rw [PrincipalGrading.piece, Module.End.mem_eigenspace_iff, ad_apply] at hx
    simp only [Nat.cast_zero, Int.cast_zero, zero_smul] at hx
    obtain ⟨u, rfl⟩ := eq_smul_of_lie_eq_zero hρ hx
    refine Submodule.mem_map.2 ⟨-(u * s) • P.e i, ?_, ?_⟩
    · rw [PrincipalGrading.piece, Module.End.mem_eigenspace_iff, ad_apply, lie_smul,
        P.lie_rhoCheck_e]
      simp
    · rw [ad_apply, lie_smul, hp, hs, smul_smul, smul_neg, neg_smul, neg_neg]
  exact (T.disjoint 0).symm.eq_bot_of_le ((le_sup_right.trans (T.sup_eq 0).le).trans hle)

/-- Degenerate case: at an empty index type (no simple roots) every choice of transversal
subspaces has `V = 0`. The generation law `span_ef` forces `𝔤 = 0`: with no `e_i, f_i` their Lie
span is `⊥`, and it is `⊤`.
Catalogue: rt-con-element-p-1-transversal-subspaces-v-i-principal-gradation. -/
theorem transversal_total_of_isEmpty {k 𝔤 ι : Type*} [Field k] [LieRing 𝔤] [LieAlgebra k 𝔤]
    [Fintype ι] [IsEmpty ι] {H : LieSubalgebra k 𝔤} {P : PrincipalGrading k 𝔤 ι H}
    (T : P.Transversal) : T.total = ⊥ := by
  have hle : LieSubalgebra.lieSpan k 𝔤 (Set.range P.e ∪ Set.range P.f) ≤ ⊥ := by
    rw [LieSubalgebra.lieSpan_le]; rintro _ (⟨j, -⟩ | ⟨j, -⟩) <;> exact isEmptyElim j
  rw [P.span_ef] at hle
  exact eq_bot_iff.2 fun x _ => (Submodule.mem_bot k).2
    ((LieSubalgebra.mem_bot x).1 (hle (LieSubalgebra.mem_top x)))

/-- Degenerate case: `V_0 = 0` for `𝔰𝔩₂`; the `(0, 0)` entry is killed by tracelessness.
Catalogue: rt-con-alternative-transversal-subspace-sl-n-opers-traceless-first-. -/
theorem firstRowPiece_sl2_zero : firstRowPiece ℚ 2 0 = ⊥ := by
  rw [eq_bot_iff]
  intro x hx
  obtain ⟨a, b, c, rfl⟩ := exists_mk2 x
  have h01 := hx 0 1 (Or.inr (by decide))
  have h10 := hx 1 0 (Or.inl (by decide))
  have h11 := hx 1 1 (Or.inl (by decide))
  simp at h01 h10 h11
  rw [Submodule.mem_bot, zero_eq_mk2, mk2_inj]
  exact ⟨by linarith, by linarith, by linarith⟩

/-- `V_1 = ℚ E_{0,1}` for `𝔰𝔩₂`.
Catalogue: rt-con-alternative-transversal-subspace-sl-n-opers-traceless-first-. -/
theorem firstRowPiece_sl2_one : firstRowPiece ℚ 2 1 = ℚ ∙ sE := by
  ext x
  obtain ⟨a, b, c, rfl⟩ := exists_mk2 x
  rw [Submodule.mem_span_singleton]
  constructor
  · intro hx
    have h00 := hx 0 0 (Or.inr (by decide))
    have h10 := hx 1 0 (Or.inl (by decide))
    simp at h00 h10
    exact ⟨b, by rw [sE, smul_mk2, mk2_inj]; exact ⟨by linarith, by ring, by linarith⟩⟩
  · rintro ⟨t, ht⟩
    rw [sE, smul_mk2, mk2_inj] at ht
    obtain ⟨rfl, rfl, rfl⟩ := ht
    refine fun i j hij => ?_
    fin_cases i <;> fin_cases j <;> simp at hij ⊢

/-- `V_i = 0` for `i ≥ n = 2`.
Catalogue: rt-con-alternative-transversal-subspace-sl-n-opers-traceless-first-. -/
theorem firstRowPiece_sl2_ge_two (i : ℕ) (hi : 2 ≤ i) : firstRowPiece ℚ 2 i = ⊥ := by
  rw [eq_bot_iff]
  intro x hx
  obtain ⟨a, b, c, rfl⟩ := exists_mk2 x
  have h00 := hx 0 0 (Or.inr (by have := (0 : Fin 2).isLt; omega))
  have h01 := hx 0 1 (Or.inr (by have := (1 : Fin 2).isLt; omega))
  have h10 := hx 1 0 (Or.inl (by decide))
  simp at h00 h01 h10
  rw [Submodule.mem_bot, zero_eq_mk2, mk2_inj]
  exact ⟨by linarith, by linarith, by linarith⟩

/-- Characterisation in its easiest instance: for `𝔰𝔩₂` the first-row components `V_i` are a
choice of transversal subspaces of the principal gradation.
Catalogue: rt-con-alternative-transversal-subspace-sl-n-opers-traceless-first-. -/
theorem firstRowPiece_sl2_transversal : ∃ T : sl2Grading.Transversal, T.V = firstRowPiece ℚ 2 := by
  have hp : ∀ i : ℤ, sl2Grading.piece i = Module.End.eigenspace (ad ℚ 𝔰 sRho) (i : ℚ) :=
    fun _ => rfl
  have hq : sl2Grading.pMinusOne = sF := by
    show ∑ _ : Fin 1, sF = sF
    simp
  have e01 : ((((0 : ℕ) : ℤ) + 1 : ℤ) : ℚ) = 1 := by norm_num
  have e0 : (((0 : ℕ) : ℤ) : ℚ) = 0 := by norm_num
  have e2 : ((((1 : ℕ) : ℤ) + 1 : ℤ) : ℚ) = 2 := by norm_num
  have e1 : (((1 : ℕ) : ℤ) : ℚ) = 1 := by norm_num
  have b2 := eig_big 2 (by norm_num) (by norm_num) (by norm_num)
  refine ⟨⟨firstRowPiece ℚ 2, fun i => ?_, fun i => ?_⟩, rfl⟩
  · match i with
    | 0 => rw [firstRowPiece_sl2_zero]; exact disjoint_bot_right
    | 1 => rw [hp, e2, b2, Submodule.map_bot]; exact disjoint_bot_left
    | i + 2 => rw [firstRowPiece_sl2_ge_two (i + 2) (by omega)]; exact disjoint_bot_right
  · match i with
    | 0 =>
      rw [firstRowPiece_sl2_zero, sup_bot_eq, hp, hp, e01, e0, hq, eig_one, eig_zero, map_adF]
    | 1 => rw [hp, hp, e2, e1, b2, Submodule.map_bot, bot_sup_eq, eig_one, firstRowPiece_sl2_one]
    | i + 2 =>
      have e : ((((i + 2 : ℕ) : ℤ) + 1 : ℤ) : ℚ) = (i : ℚ) + 3 := by push_cast; ring
      have e' : (((i + 2 : ℕ) : ℤ) : ℚ) = (i : ℚ) + 2 := by push_cast; ring
      have hi : (0 : ℚ) ≤ i := Nat.cast_nonneg i
      rw [hp, hp, e, e', eig_big _ (by positivity) (fun h => by linarith) (fun h => by linarith),
        eig_big _ (by positivity) (fun h => by linarith) (fun h => by linarith), Submodule.map_bot,
        firstRowPiece_sl2_ge_two (i + 2) (by omega), bot_sup_eq]

/-- The first-row choice of transversal subspaces of the principal gradation of `𝔰𝔩₂(ℚ)`:
`V_0 = 0`, `V_1 = ℚE`, `V_i = 0` for `i ≥ 2` (Frenkel §4.2.4–4.2.5, exponent `1`).
Catalogue: rt-con-element-p-1-transversal-subspaces-v-i-principal-gradation. -/
def sl2Transversal : sl2Grading.Transversal :=
  firstRowPiece_sl2_transversal.choose

theorem sl2Transversal_V : sl2Transversal.V = firstRowPiece ℚ 2 :=
  firstRowPiece_sl2_transversal.choose_spec

/-- For `𝔰𝔩₂` the first-row transversal subspace is `ℚE = 𝔫`.
Catalogue: rt-con-alternative-transversal-subspace-sl-n-opers-traceless-first-. -/
theorem firstRowTransversal_sl2 : firstRowTransversal ℚ 2 = ℚ ∙ sE := by
  ext x
  obtain ⟨a, b, c, rfl⟩ := exists_mk2 x
  rw [Submodule.mem_span_singleton]
  constructor
  · intro hx
    have h10 := hx 1 0 (by decide)
    have h11 := hx 1 1 (by decide)
    simp at h10 h11
    exact ⟨b, by rw [sE, smul_mk2, mk2_inj]; exact ⟨by linarith, by ring, by linarith⟩⟩
  · rintro ⟨t, ht⟩
    rw [sE, smul_mk2, mk2_inj] at ht
    obtain ⟨rfl, rfl, rfl⟩ := ht
    refine fun i j hij => ?_
    fin_cases i <;> fin_cases j <;> simp at hij ⊢

/-- For `𝔰𝔩₃`: `E_{0,2}` lies in the first-row transversal subspace and `E_{1,2}` does not.
Catalogue: rt-con-alternative-transversal-subspace-sl-n-opers-traceless-first-. -/
theorem firstRowTransversal_sl3 :
    SpecialLinear.single (0 : Fin 3) 2 (by decide) (1 : ℚ) ∈ firstRowTransversal ℚ 3 ∧
      SpecialLinear.single (1 : Fin 3) 2 (by decide) (1 : ℚ) ∉ firstRowTransversal ℚ 3 := by
  constructor
  · intro a b ha
    simp [Ne.symm ha]
  · intro h
    have := h 1 2 (by decide)
    simp at this

/-- Test for type `A₂` (`GL₃`): `Δ = 1 + 1 + 2 = 4`.
Catalogue: rt-not-invariant-delta-2. -/
theorem twoRhoCheckRho_gl3 : gl3Base.twoRhoCheckRho = 4 := by
  simp only [Base.twoRhoCheckRho, gl3_height]
  decide

/-- Agreement with `2⟨ρ̌, ρ⟩` for `GL₃`: `2Δ = ⟨2ρ, 2ρ̌⟩ = ⟨(2,0,-2), (2,0,-2)⟩ = 8`.
Catalogue: rt-not-invariant-delta-2. -/
theorem twoRhoCheckRho_gl3_pairing :
    2 * (gl3Base.twoRhoCheckRho : ℤ) =
      gl3.toLinearMap (gl3.root 0 + gl3.root 1 + gl3.root 2)
        (gl3.coroot 0 + gl3.coroot 1 + gl3.coroot 2) := by
  have h4 : gl3Base.twoRhoCheckRho = 4 := by
    simp only [Base.twoRhoCheckRho, gl3_height]
    decide
  have hr : gl3.root 0 + gl3.root 1 + gl3.root 2 = (2, 0, -2) := by decide
  have hc : gl3.coroot 0 + gl3.coroot 1 + gl3.coroot 2 = (2, 0, -2) := by decide
  rw [h4, hr, hc]
  show (2 : ℤ) * ((4 : ℕ) : ℤ) = dot3 (2, 0, -2) (2, 0, -2)
  rw [dot3_apply]
  norm_num

/-- Degenerate case: the empty root system (`G` a torus) has `Δ = 0`.
Catalogue: rt-not-invariant-delta-2. -/
theorem twoRhoCheckRho_torus2 : torus2Base.twoRhoCheckRho = 0 := by
  simp [Base.twoRhoCheckRho]

/-- The footnote formula `Δ = Σ_i (d_i choose 2)` holds for `A₂` with `d_i` the degrees `2, 3`
of the invariants and fails with `d_i` the exponents `1, 2`; `A₁ × A₁` has `Δ = 2`.
Catalogue: rt-not-invariant-delta-2. -/
theorem twoRhoCheckRho_footnote :
    gl3Base.twoRhoCheckRho = Nat.choose 2 2 + Nat.choose 3 2 ∧
      gl3Base.twoRhoCheckRho ≠ Nat.choose 1 2 + Nat.choose 2 2 ∧
      a1a1Base.twoRhoCheckRho = 2 := by
  simp only [Base.twoRhoCheckRho, gl3_height, a1a1_height]
  decide

/-- `T` unfolded: the diagonal shift of `η_r`, times the pole factor `∏ (ζ + t_i)^{-n}`. -/
lemma diagonalTranslatePole_apply (R : Type) [Field R] (n : ℕ)
    (η : ∀ r : ℕ, MvPowerSeries (Fin r) R) (r : ℕ) :
    MvPowerSeries.diagonalTranslatePole R n η r = MvPowerSeries.diagonalShift R r (η r) *
      ∏ i : Fin r, (MvPowerSeries.C (HahnSeries.single (1 : ℤ) (1 : R)) +
        MvPowerSeries.X i)⁻¹ ^ n :=
  rfl

/-- The diagonal shift unfolded: substitute `t_i ↦ ζ + t_i`, read coefficientwise in `t`. -/
lemma diagonalShift_apply (R : Type) [Field R] (r : ℕ) (η : MvPowerSeries (Fin r) R) :
    MvPowerSeries.diagonalShift R r η =
      @id (MvPowerSeries (Fin r) (LaurentSeries R)) fun b : Fin r →₀ ℕ =>
        HahnSeries.ofPowerSeries ℤ R (PowerSeries.mk fun j =>
          MvPowerSeries.coeff (b.optionElim j) (MvPowerSeries.subst (fun i : Fin r =>
            (MvPowerSeries.X none + MvPowerSeries.X (some i) :
              MvPowerSeries (Option (Fin r)) R)) η)) :=
  rfl

/-- `T(1/t) = (ζ + t)^{-1}`, whose constant term in `t` is `ζ^{-1}`.
Catalogue: rt-con-operator-t-k-c-0-k. -/
theorem diagonalTranslate_inv_t :
    MvPowerSeries.constantCoeff (MvPowerSeries.diagonalTranslatePole ℚ 1 (fun _ => 1) 1) =
      (HahnSeries.single (1 : ℤ) (1 : ℚ))⁻¹ := by
  have ha : MvPowerSeries.HasSubst (fun i : Fin 1 =>
      (MvPowerSeries.X none + MvPowerSeries.X (some i) : MvPowerSeries (Option (Fin 1)) ℚ)) :=
    MvPowerSeries.hasSubst_of_constantCoeff_zero fun i => by simp
  have hs : MvPowerSeries.subst (fun i : Fin 1 =>
      (MvPowerSeries.X none + MvPowerSeries.X (some i) : MvPowerSeries (Option (Fin 1)) ℚ))
      (1 : MvPowerSeries (Fin 1) ℚ) = 1 := by
    rw [← MvPowerSeries.coe_substAlgHom ha, map_one]
  have hm : PowerSeries.mk (fun j => MvPowerSeries.coeff ((0 : Fin 1 →₀ ℕ).optionElim j)
      (1 : MvPowerSeries (Option (Fin 1)) ℚ)) = 1 := by
    ext j
    rw [PowerSeries.coeff_mk, MvPowerSeries.coeff_one, PowerSeries.coeff_one,
      Finsupp.optionElim_zero]
    by_cases hj : j = 0
    · subst hj; simp
    · rw [if_neg (by simpa using hj), if_neg hj]
  rw [diagonalTranslatePole_apply, diagonalShift_apply]
  simp only [map_mul, map_prod, map_pow, MvPowerSeries.constantCoeff_inv, map_add,
    MvPowerSeries.constantCoeff_C, MvPowerSeries.constantCoeff_X, add_zero]
  rw [← MvPowerSeries.coeff_zero_eq_constantCoeff_apply, MvPowerSeries.coeff_apply]
  dsimp only [id]
  simp only [hs, hm, map_one, one_mul, pow_one, Fin.prod_univ_one]

/-- `T(t) = ζ + t`, whose constant term in `t` is `ζ` (the shift is by `+ζ`).
Catalogue: rt-con-operator-t-k-c-0-k. -/
theorem diagonalTranslate_t :
    MvPowerSeries.constantCoeff
        (MvPowerSeries.diagonalTranslatePole ℚ 0 (fun r => ∑ i : Fin r, MvPowerSeries.X i) 1) =
      HahnSeries.single (1 : ℤ) (1 : ℚ) := by
  have ha : MvPowerSeries.HasSubst (fun i : Fin 1 =>
      (MvPowerSeries.X none + MvPowerSeries.X (some i) : MvPowerSeries (Option (Fin 1)) ℚ)) :=
    MvPowerSeries.hasSubst_of_constantCoeff_zero fun i => by simp
  have hs : MvPowerSeries.subst (fun i : Fin 1 =>
      (MvPowerSeries.X none + MvPowerSeries.X (some i) : MvPowerSeries (Option (Fin 1)) ℚ))
      (∑ i : Fin 1, MvPowerSeries.X i : MvPowerSeries (Fin 1) ℚ) =
      MvPowerSeries.X none + MvPowerSeries.X (some 0) := by
    rw [← MvPowerSeries.coe_substAlgHom ha, map_sum, Fin.sum_univ_one,
      MvPowerSeries.coe_substAlgHom, MvPowerSeries.subst_X ha]
  have hm : PowerSeries.mk (fun j => MvPowerSeries.coeff ((0 : Fin 1 →₀ ℕ).optionElim j)
      (MvPowerSeries.X none + MvPowerSeries.X (some 0) : MvPowerSeries (Option (Fin 1)) ℚ)) =
      PowerSeries.X := by
    ext j
    rw [PowerSeries.coeff_mk, map_add, MvPowerSeries.coeff_X, MvPowerSeries.coeff_X,
      PowerSeries.coeff_X, Finsupp.optionElim_zero]
    simp [Finsupp.single_eq_single_iff]
  rw [diagonalTranslatePole_apply, diagonalShift_apply]
  simp only [pow_zero, Finset.prod_const_one, mul_one]
  rw [← MvPowerSeries.coeff_zero_eq_constantCoeff_apply, MvPowerSeries.coeff_apply]
  dsimp only [id]
  simp only [hs, hm, HahnSeries.ofPowerSeries_X]

/-- The diagonal shift fixes the constant series `1`. -/
lemma diagonalShift_one (R : Type) [Field R] (r : ℕ) :
    MvPowerSeries.diagonalShift R r 1 = 1 := by
  have ha : MvPowerSeries.HasSubst (fun i : Fin r =>
      (MvPowerSeries.X none + MvPowerSeries.X (some i) : MvPowerSeries (Option (Fin r)) R)) :=
    MvPowerSeries.hasSubst_of_constantCoeff_zero fun i => by simp
  have hs : MvPowerSeries.subst (fun i : Fin r =>
      (MvPowerSeries.X none + MvPowerSeries.X (some i) : MvPowerSeries (Option (Fin r)) R))
      (1 : MvPowerSeries (Fin r) R) = 1 := by
    rw [← MvPowerSeries.coe_substAlgHom ha, map_one]
  rw [diagonalShift_apply]
  refine MvPowerSeries.ext fun b => ?_
  rw [MvPowerSeries.coeff_apply]
  dsimp only [id]
  rw [hs, MvPowerSeries.coeff_one]
  by_cases hb : b = 0
  · subst hb
    rw [if_pos rfl, ← map_one (HahnSeries.ofPowerSeries ℤ R)]
    congr 1
    refine PowerSeries.ext fun j => ?_
    rw [PowerSeries.coeff_mk, MvPowerSeries.coeff_one, PowerSeries.coeff_one,
      Finsupp.optionElim_zero]
    by_cases hj : j = 0
    · subst hj; simp
    · rw [if_neg (by simpa using hj), if_neg hj]
  · rw [if_neg hb, ← map_zero (HahnSeries.ofPowerSeries ℤ R)]
    congr 1
    refine PowerSeries.ext fun j => ?_
    rw [PowerSeries.coeff_mk, MvPowerSeries.coeff_one,
      if_neg (Finsupp.optionElim_ne_zero_of_right _ _ hb), map_zero]

/-- `T(t) = ζ + t`, whose coefficient of `t` is `1`. This reads the `t`-dependence of
`T`: the shift `t ↦ ζ` (no `t` left) gives `0`, and `t ↦ ζ + 2t` gives `2`.
Catalogue: rt-con-operator-t-k-c-0-k. -/
theorem diagonalTranslatePole_t_coeff_t :
    MvPowerSeries.coeff (Finsupp.single 0 1)
        (MvPowerSeries.diagonalTranslatePole ℚ 0 (fun r => ∑ i : Fin r, MvPowerSeries.X i) 1) =
      1 := by
  have ha : MvPowerSeries.HasSubst (fun i : Fin 1 =>
      (MvPowerSeries.X none + MvPowerSeries.X (some i) : MvPowerSeries (Option (Fin 1)) ℚ)) :=
    MvPowerSeries.hasSubst_of_constantCoeff_zero fun i => by simp
  have hs : MvPowerSeries.subst (fun i : Fin 1 =>
      (MvPowerSeries.X none + MvPowerSeries.X (some i) : MvPowerSeries (Option (Fin 1)) ℚ))
      (∑ i : Fin 1, MvPowerSeries.X i : MvPowerSeries (Fin 1) ℚ) =
      MvPowerSeries.X none + MvPowerSeries.X (some 0) := by
    rw [← MvPowerSeries.coe_substAlgHom ha, map_sum, Fin.sum_univ_one,
      MvPowerSeries.coe_substAlgHom, MvPowerSeries.subst_X ha]
  have hm : PowerSeries.mk (fun j => MvPowerSeries.coeff
      ((Finsupp.single (0 : Fin 1) 1).optionElim j)
      (MvPowerSeries.X none + MvPowerSeries.X (some 0) : MvPowerSeries (Option (Fin 1)) ℚ)) =
      1 := by
    ext j
    rw [PowerSeries.coeff_mk, map_add, MvPowerSeries.coeff_X, MvPowerSeries.coeff_X,
      PowerSeries.coeff_one]
    have e0 := Finsupp.optionElim_apply_none j (Finsupp.single (0 : Fin 1) 1)
    have e1 := Finsupp.optionElim_apply_some j (Finsupp.single (0 : Fin 1) 1) 0
    rw [if_neg (fun h => by rw [h] at e1; simp at e1)]
    by_cases hj : j = 0
    · subst hj
      rw [if_pos ?_, if_pos rfl, zero_add]
      ext a
      rcases a with _ | i
      · simp
      · rw [Subsingleton.elim i 0]; simp
    · rw [if_neg (fun h => by rw [h] at e0; simp at e0; exact hj e0.symm), if_neg hj, add_zero]
  rw [diagonalTranslatePole_apply, diagonalShift_apply]
  simp only [pow_zero, Finset.prod_const_one, mul_one]
  rw [MvPowerSeries.coeff_apply]
  dsimp only [id]
  simp only [hs, hm, map_one]

/-- `T(1/t) = (ζ + t)^{-1} = ζ^{-1} - ζ^{-2} t + ⋯`, whose coefficient of `t` is
`-ζ^{-2}`.
Catalogue: rt-con-operator-t-k-c-0-k. -/
theorem diagonalTranslatePole_inv_t_coeff_t :
    MvPowerSeries.coeff (Finsupp.single 0 1)
        (MvPowerSeries.diagonalTranslatePole ℚ 1 (fun _ => 1) 1) =
      -(HahnSeries.single (2 : ℤ) (1 : ℚ))⁻¹ := by
  rw [diagonalTranslatePole_apply, diagonalShift_one, one_mul, Fin.prod_univ_one, pow_one,
    MvPowerSeries.coeff_inv, if_neg (by simp), Finsupp.antidiagonal_single]
  simp [Finset.Nat.sum_antidiagonal_eq_sum_range_succ_mk, Finset.sum_range_succ,
    MvPowerSeries.coeff_C, MvPowerSeries.coeff_X, MvPowerSeries.coeff_zero_eq_constantCoeff_apply]
  exact pos_iff_ne_zero.mpr (by simp)

/-- Degenerate case: the component `r = 0` of `T` (no variables, empty pole product) is the
identity on constants, at every pole order `n`.
Catalogue: rt-con-operator-t-k-c-0-k. -/
theorem diagonalTranslatePole_zero_component (n : ℕ) :
    MvPowerSeries.diagonalTranslatePole ℚ n (fun _ => 1) 0 = 1 := by
  rw [diagonalTranslatePole_apply, diagonalShift_one, Finset.univ_eq_empty,
    Finset.prod_empty, mul_one]

end TransversalSanity
