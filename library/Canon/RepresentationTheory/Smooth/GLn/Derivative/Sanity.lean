import Canon.Lemmas.RepresentationTheory.MirabolicModulus
import Canon.RepresentationTheory.Smooth.GLn.Derivative
import Canon.NumberTheory.Automorphic.TraceFormula.Parabolic
import Mathlib.Data.Fin.Tuple.Take
import Mathlib.LinearAlgebra.Matrix.Transvection

universe u

noncomputable section

open Matrix Matrix.GeneralLinearGroup Representation MeasureTheory.Measure

namespace GLnDerivativeSanity

/-- `V(N) = 0` when `N` acts trivially. -/
theorem degenerateSubspace_eq_bot_of_forall {N W : Type*} [Group N] [TopologicalSpace N]
    [AddCommGroup W] [Module ℂ W] (ρ : Representation ℂ N W) (h : ∀ n v, ρ n v = v) :
    degenerateSubspace ρ = ⊥ :=
  eq_bot_iff.2 (iSup_le fun _ => Submodule.span_le.2 fun _ ⟨k, _, v, hv⟩ => by
    rw [hv, h, sub_self]; exact zero_mem _)

/-- A quotient of a subsingleton module is a subsingleton. -/
theorem subsingleton_quotient {W : Type*} [AddCommGroup W] [Module ℂ W] [Subsingleton W]
    (S : Submodule ℂ W) : Subsingleton (W ⧸ S) :=
  ⟨fun a b => by
    obtain ⟨a, rfl⟩ := Submodule.mkQ_surjective S a
    obtain ⟨b, rfl⟩ := Submodule.mkQ_surjective S b
    rw [Subsingleton.elim a b]⟩

/-- Elements of `Ind_H^G σ` satisfy `f(hg) = σ(h) f(g)`. -/
theorem smoothInductionSpace_apply_mul {G U : Type*} [Group G] [TopologicalSpace G]
    [AddCommGroup U] [Module ℂ U] (H : Subgroup G) (σ : Representation ℂ H U)
    (f : G → U) (hf : f ∈ H.smoothInductionSpace σ) (h : H) (g : G) : f (h * g) = σ h (f g) := by
  refine Submodule.iSup_induction _ (motive := fun f => f (h * g) = σ h (f g)) hf
    (fun K f hf => hf.1 h g) (by simp only [Pi.zero_apply, map_zero]) fun f₁ f₂ h₁ h₂ => ?_
  simp only [Pi.add_apply, h₁, h₂, map_add]

/-- `finSigmaFinEquiv` on the blocks of a composition is `Composition.embedding`. -/
theorem finSigmaFinEquiv_blocksFun {N : ℕ} (c : Composition N)
    (x : (i : Fin c.length) × Fin (c.blocksFun i)) :
    finCongr c.sum_blocksFun (finSigmaFinEquiv x) = c.embedding x.1 x.2 := by
  ext
  simp only [finCongr_apply, Fin.val_cast, finSigmaFinEquiv_apply, Composition.coe_embedding]
  rw [Composition.sizeUpTo, ← Fin.ofFn_take_get c.blocks x.1.2.le, List.sum_ofFn]
  rfl

/-- `1 + 1 = 2`, for the partition `(1, 1)`. -/
theorem sum_one_one : 2 = ∑ i : Fin 2, ![1, 1] i := by simp [Fin.sum_univ_two]

variable {F : Type*} [Field F]

/-- `u(x) = [[1, x], [0, 1]]` in `G_2`. -/
def unipotentTwo (x : F) : GL (Fin 2) F :=
  ⟨!![1, x; 0, 1], !![1, -x; 0, 1], by simp [Matrix.one_fin_two],
    by simp [Matrix.one_fin_two]⟩

/-- `v = 1 + a E_{1,3} + b E_{2,3}` (1-indexed) in `G_3`. -/
def unipotentThree (a b : F) : GL (Fin 3) F :=
  ⟨!![1, 0, a; 0, 1, b; 0, 0, 1], !![1, 0, -a; 0, 1, -b; 0, 0, 1],
    by ext i j; fin_cases i <;> fin_cases j <;> simp [Matrix.mul_apply, Fin.sum_univ_three],
    by ext i j; fin_cases i <;> fin_cases j <;> simp [Matrix.mul_apply, Fin.sum_univ_three]⟩

/-- The lower unipotent `[[1, 0], [1, 1]]` of `G_2`, reindexed to `GL (Fin (1 + 1))`. -/
def lowerTwoBlock : GL (Fin (∑ i : Fin 2, ![1, 1] i)) F :=
  Units.map (reindexAlgEquiv F F (finCongr sum_one_one)).toMonoidHom
    ⟨!![1, 0; 1, 1], !![1, 0; -1, 1], by simp [Matrix.one_fin_two], by simp [Matrix.one_fin_two]⟩

/-- `[[1, x], [0, 1]]` has last row `(0, 1)`, so lies in `P_2`. -/
theorem unipotentTwo_mem_mirabolic (x : F) : unipotentTwo x ∈ mirabolic F (Fin.last 1) :=
  (mem_mirabolic F).2 (funext fun j => by fin_cases j <;> rfl)

/-- `[[1, 0], [x, 1]]` with `x ≠ 0` has last row `(x, 1)`: not in `P_2`. -/
theorem lowerTwo_not_mem_mirabolic (x : F) (hx : x ≠ 0) :
    (⟨!![1, 0; x, 1], !![1, 0; -x, 1], by simp [Matrix.one_fin_two],
      by simp [Matrix.one_fin_two]⟩ : GL (Fin 2) F) ∉
      mirabolic F (Fin.last 1) := fun h => hx (congrFun ((mem_mirabolic F).1 h) 0)

/-- `P_1 = {e}`: the only `1 × 1` matrix with last row `(1)` is `1`. -/
theorem mirabolic_one_eq_bot : mirabolic F (Fin.last 0) = ⊥ :=
  eq_bot_iff.2 fun g hg => Subgroup.mem_bot.2 (Matrix.GeneralLinearGroup.ext fun i j => by
    fin_cases i; fin_cases j; exact congrFun ((mem_mirabolic F).1 hg) _)

/-- `ι(a) = diag(a, 1)` for `a ∈ G_1 = F^×`. -/
theorem mirabolicEmbedding_scalar (a : Fˣ) :
    (((mirabolicEmbedding F 1 (scalar (Fin 1) a) : mirabolic F (Fin.last 1)) : GL (Fin 2) F) :
      Matrix (Fin 2) (Fin 2) F) = !![(a : F), 0; 0, 1] := by
  ext i j
  fin_cases i <;> fin_cases j <;> rfl

/-- `π ∘ ι = id`: the upper-left block of `diag(g, 1)` is `g`. -/
theorem mirabolicProjection_embedding (p : ℕ) (g : GL (Fin p) F) :
    mirabolicProjection F p (mirabolicEmbedding F p g) = g :=
  Matrix.GeneralLinearGroup.ext fun i j => by simp [mirabolicProjection, mirabolicEmbedding]

/-- `π(u(x)) = 1`. -/
theorem mirabolicProjection_unipotentTwo (x : F) :
    mirabolicProjection F 1 ⟨unipotentTwo x, unipotentTwo_mem_mirabolic x⟩ = 1 :=
  Matrix.GeneralLinearGroup.ext fun i j => by
    fin_cases i; fin_cases j; rfl

/-- `u(x) ∈ V_2` for every `x`. -/
theorem unipotentTwo_mem_mirabolicUnipotent (x : F) :
    (⟨unipotentTwo x, unipotentTwo_mem_mirabolic x⟩ : mirabolic F (Fin.last 1)) ∈
      mirabolicUnipotent F 1 :=
  MonoidHom.mem_ker.2 (mirabolicProjection_unipotentTwo x)

/-- `G_p ∩ V_{p+1} = {e}`: `diag(g, 1) ∈ V` iff `g = 1`. -/
theorem mirabolicEmbedding_mem_unipotent_iff (p : ℕ) (g : GL (Fin p) F) :
    mirabolicEmbedding F p g ∈ mirabolicUnipotent F p ↔ g = 1 := by
  rw [MonoidHom.mem_ker, mirabolicProjection_embedding]

/-- `P_{p+1} ⊂ H`: `diag(m, 1) ∈ H` for `m ∈ P_{p+1}`. -/
theorem mirabolicEmbedding_mem_thetaDomain (p : ℕ) (m : GL (Fin (p + 1)) F)
    (hm : m ∈ mirabolic F (Fin.last p)) :
    mirabolicEmbedding F (p + 1) m ∈ mirabolicThetaDomain F p := by
  rw [Subgroup.mem_comap, mirabolicProjection_embedding]
  exact hm

/-- `V_{p+2} ⊂ H`. -/
theorem mirabolicUnipotent_le_thetaDomain (p : ℕ) :
    mirabolicUnipotent F (p + 1) ≤ mirabolicThetaDomain F p := fun v hv => by
  rw [Subgroup.mem_comap, MonoidHom.mem_ker.1 hv]
  exact one_mem _

/-- `u(x) ∈ H` for `n = 2`. -/
theorem unipotentTwo_mem_thetaDomain (x : F) :
    (⟨unipotentTwo x, unipotentTwo_mem_mirabolic x⟩ : mirabolic F (Fin.last 1)) ∈
      mirabolicThetaDomain F 0 :=
  mirabolicUnipotent_le_thetaDomain 0 (unipotentTwo_mem_mirabolicUnipotent x)

/-- `θ(u(x)) = ψ(x)` on `H ⊂ P_2`. -/
theorem mirabolicThetaExt_unipotentTwo (ψ : AddChar F ℂ) (x : F) :
    ((mirabolicThetaExt F ψ 0 ⟨_, unipotentTwo_mem_thetaDomain x⟩ : ℂˣ) : ℂ) = ψ x :=
  rfl

/-- `θ(v) = ψ(v_{n-1,n})` for `v ∈ V_n`, `n = 2`: `θ(u(x)) = ψ(x)`. -/
theorem mirabolicCharacter_unipotentTwo (ψ : AddChar F ℂ) (x : F) :
    ((mirabolicCharacter F ψ 0 ⟨_, unipotentTwo_mem_mirabolicUnipotent x⟩ : ℂˣ) : ℂ) = ψ x :=
  rfl

/-- `θ((v_{ij})) = ψ(v_{n-1,n})` on `V_n`, every `n = p + 2`. -/
theorem mirabolicCharacter_apply (ψ : AddChar F ℂ) (p : ℕ) (v : mirabolicUnipotent F (p + 1)) :
    ((mirabolicCharacter F ψ p v : ℂˣ) : ℂ) =
      ψ ((v.1.1 : Matrix (Fin (p + 1 + 1)) (Fin (p + 1 + 1)) F) (Fin.last p).castSucc
        (Fin.last (p + 1))) :=
  rfl

/-- The embedding `P_{p+1} → H` is `m ↦ diag(m, 1)`. -/
theorem mirabolicThetaDomainEmbedding_coe (p : ℕ) (m : mirabolic F (Fin.last p)) :
    ((mirabolicThetaDomainEmbedding F p m : mirabolicThetaDomain F p) :
      mirabolic F (Fin.last (p + 1))) = mirabolicEmbedding F (p + 1) m :=
  rfl

/-- `θ` is trivial on `P_{n-1}`. -/
theorem mirabolicThetaExt_domainEmbedding (ψ : AddChar F ℂ) (p : ℕ)
    (m : mirabolic F (Fin.last p)) :
    mirabolicThetaExt F ψ p (mirabolicThetaDomainEmbedding F p m) = 1 := by
  ext
  simp [mirabolicThetaExt, mirabolicThetaDomainEmbedding, mirabolicEmbedding]

/-- `1 + a E_{1,3} + b E_{2,3}` has last row `(0, 0, 1)`, so lies in `P_3`. -/
theorem unipotentThree_mem_mirabolic (a b : F) : unipotentThree a b ∈ mirabolic F (Fin.last 2) :=
  (mem_mirabolic F).2 (funext fun j => by fin_cases j <;> rfl)

/-- `1 + a E_{1,3} + b E_{2,3} ∈ V_3`: its upper-left `2 × 2` block is the identity. -/
theorem unipotentThree_mem_mirabolicUnipotent (a b : F) :
    (⟨unipotentThree a b, unipotentThree_mem_mirabolic a b⟩ : mirabolic F (Fin.last 2)) ∈
      mirabolicUnipotent F 2 :=
  MonoidHom.mem_ker.2 (Matrix.GeneralLinearGroup.ext fun i j => by
    fin_cases i <;> fin_cases j <;> rfl)

/-- `θ(1 + a E_{1,3} + b E_{2,3}) = ψ(b)`: `θ` reads row `n - 1 = 2`, not row `1`. -/
theorem mirabolicCharacter_unipotentThree (ψ : AddChar F ℂ) (a b : F) :
    ((mirabolicCharacter F ψ 1 ⟨_, unipotentThree_mem_mirabolicUnipotent a b⟩ : ℂˣ) : ℂ) = ψ b :=
  rfl

/-- For `ψ ≠ 1`, `θ ≠ 1` (tested on `1 + c E_{n-1,n}`). -/
theorem mirabolicCharacter_ne_one (ψ : AddChar F ℂ) (hψ : ψ ≠ 1) (p : ℕ) :
    mirabolicCharacter F ψ p ≠ 1 := by
  obtain ⟨c, hc⟩ := AddChar.ne_one_iff.1 hψ
  have hne : (Fin.last p).castSucc ≠ Fin.last (p + 1) := (Fin.castSucc_lt_last _).ne
  let T : GL (Fin (p + 2)) F := GeneralLinearGroup.mkOfDetNeZero
    (transvection (Fin.last p).castSucc (Fin.last (p + 1)) c)
    (by rw [det_transvection_of_ne _ _ hne]; exact one_ne_zero)
  have hT : T ∈ mirabolic F (Fin.last (p + 1)) := by
    rw [mem_mirabolic]
    ext j
    simp [T, transvection, Matrix.one_apply, Pi.single_apply, eq_comm]
  have hV : (⟨T, hT⟩ : mirabolic F (Fin.last (p + 1))) ∈ mirabolicUnipotent F (p + 1) := by
    refine MonoidHom.mem_ker.2 (Matrix.GeneralLinearGroup.ext fun i j => ?_)
    simp [mirabolicProjection, T, transvection, Matrix.one_apply, (Fin.castSucc_lt_last j).ne']
  intro h
  have := congrArg (fun χ => ((χ ⟨⟨T, hT⟩, hV⟩ : ℂˣ) : ℂ)) h
  simp [mirabolicCharacter, mirabolicThetaExt, T, transvection, hne] at this
  exact hc this

/-- For `u ∈ V_{p+1}`, `N = u - 1` is supported in the last column above the corner. -/
theorem mirabolicUnipotent_sub_one_apply (p : ℕ) (u : mirabolic F (Fin.last p))
    (hu : u ∈ mirabolicUnipotent F p) (i j : Fin (p + 1)) :
    ((u : GL (Fin (p + 1)) F) - 1 : Matrix (Fin (p + 1)) (Fin (p + 1)) F) i j =
      if j = Fin.last p ∧ i ≠ Fin.last p then
        ((u : GL (Fin (p + 1)) F) : Matrix (Fin (p + 1)) (Fin (p + 1)) F) i j
      else 0 := by
  have hrow := (mem_mirabolic F).1 u.2
  have hker := congrArg (fun g : GL (Fin p) F => (g : Matrix (Fin p) (Fin p) F))
    (MonoidHom.mem_ker.1 hu)
  rw [Matrix.sub_apply]
  induction j using Fin.lastCases with
  | last =>
    induction i using Fin.lastCases with
    | last => simp [congrFun hrow (Fin.last p)]
    | cast i => simp [(Fin.castSucc_lt_last i).ne, (Fin.castSucc_lt_last i).ne', Matrix.one_apply]
  | cast j =>
    have hj := (Fin.castSucc_lt_last j).ne
    induction i using Fin.lastCases with
    | last => simp [congrFun hrow j.castSucc, hj, hj.symm, Matrix.one_apply]
    | cast i =>
      have := congrFun (congrFun hker i) j
      simp only [mirabolicProjection, MonoidHom.coe_toHomUnits, MonoidHom.coe_mk, OneHom.coe_mk,
        submatrix_apply, Units.val_one] at this
      simp [this, hj, Matrix.one_apply, Fin.castSucc_inj]

/-- `N = u - 1` for `u ∈ V_{p+1}` squares to zero. -/
theorem mirabolicUnipotent_sub_one_sq (p : ℕ) (u : mirabolic F (Fin.last p))
    (hu : u ∈ mirabolicUnipotent F p) :
    ((u : GL (Fin (p + 1)) F) - 1 : Matrix (Fin (p + 1)) (Fin (p + 1)) F) *
      ((u : GL (Fin (p + 1)) F) - 1) = 0 := by
  ext i j
  rw [Matrix.mul_apply, Matrix.zero_apply]
  refine Finset.sum_eq_zero fun k _ => ?_
  rw [mirabolicUnipotent_sub_one_apply p u hu i k, mirabolicUnipotent_sub_one_apply p u hu k j]
  by_cases hk : k = Fin.last p <;> simp [hk]

/-- `diag(a, …, a, 1)`, the image of the scalar `a` of `G_p` in `P_{p+1}`. -/
theorem mirabolicEmbedding_scalar_coe (p : ℕ) (a : Fˣ) :
    (((mirabolicEmbedding F p (scalar (Fin p) a) : mirabolic F (Fin.last p)) :
      GL (Fin (p + 1)) F) : Matrix (Fin (p + 1)) (Fin (p + 1)) F) =
      diagonal fun i => if i = Fin.last p then 1 else (a : F) := by
  ext i j
  induction i using Fin.lastCases <;> induction j using Fin.lastCases <;>
    simp [mirabolicEmbedding, diagonal_apply, Matrix.one_apply, (Fin.castSucc_lt_last _).ne,
      (Fin.castSucc_lt_last _).ne', Fin.castSucc_inj]

/-- One block: the parabolic is all of `G_n`. -/
theorem blockUpperParabolic_one_block (m : ℕ) :
    blockUpperParabolic F (fun _ : Fin 1 => m) = ⊤ :=
  eq_top_iff.2 fun _ _ _ _ hij => absurd hij (not_lt.2 (le_of_eq (Subsingleton.elim _ _)))

/-- The `i`-th component of the Levi projection is the `i`-th diagonal block. -/
theorem blockLeviProjection_apply {r : ℕ} (n : Fin r → ℕ) (g : blockUpperParabolic F n) (i : Fin r)
    (a c : Fin (n i)) :
    ((blockLeviProjection F n g i : GL (Fin (n i)) F) : Matrix (Fin (n i)) (Fin (n i)) F) a c =
      (g.1 : Matrix (Fin (∑ i, n i)) (Fin (∑ i, n i)) F) (finSigmaFinEquiv ⟨i, a⟩)
        (finSigmaFinEquiv ⟨i, c⟩) :=
  rfl

/-- `g ∈ ker(P → M)` iff every diagonal block of `g` is the identity. -/
theorem blockLeviProjection_eq_one_iff {r : ℕ} (n : Fin r → ℕ) (g : blockUpperParabolic F n) :
    blockLeviProjection F n g = 1 ↔ ∀ i a c,
      (g.1 : Matrix (Fin (∑ i, n i)) (Fin (∑ i, n i)) F) (finSigmaFinEquiv ⟨i, a⟩)
        (finSigmaFinEquiv ⟨i, c⟩) = (1 : Matrix (Fin (n i)) (Fin (n i)) F) a c := by
  simp only [funext_iff, Pi.one_apply, Matrix.GeneralLinearGroup.ext_iff]
  exact Iff.rfl

/-- For the partition `(1, 1)`, the lower unipotent `[[1, 0], [1, 1]]` is not in the parabolic. -/
theorem lowerTwoBlock_not_mem_blockUpperParabolic :
    (lowerTwoBlock : GL (Fin (∑ i : Fin 2, ![1, 1] i)) F) ∉ blockUpperParabolic F ![1, 1] := by
  intro h
  have h10 := h (i := finSigmaFinEquiv ⟨1, ⟨0, by simp⟩⟩) (j := finSigmaFinEquiv ⟨0, ⟨0, by simp⟩⟩)
    (by simp)
  have hi : (finCongr sum_one_one).symm
      (finSigmaFinEquiv (⟨1, ⟨0, by simp⟩⟩ : (i : Fin 2) × Fin (![1, 1] i))) = 1 :=
    Fin.ext (by simp [finSigmaFinEquiv_apply])
  have hj : (finCongr sum_one_one).symm
      (finSigmaFinEquiv (⟨0, ⟨0, by simp⟩⟩ : (i : Fin 2) × Fin (![1, 1] i))) = 0 :=
    Fin.ext (by simp [finSigmaFinEquiv_apply])
  have : (!![1, 0; 1, 1] : Matrix (Fin 2) (Fin 2) F)
      ((finCongr sum_one_one).symm (finSigmaFinEquiv ⟨1, ⟨0, by simp⟩⟩))
      ((finCongr sum_one_one).symm (finSigmaFinEquiv ⟨0, ⟨0, by simp⟩⟩)) = 0 := h10
  rw [hi, hj] at this
  simp at this

/-- `blockUpperParabolic` of the blocks of a composition `c` is `standardParabolic c`, reindexed
along `∑ c_i = n`. -/
theorem blockUpperParabolic_comap_eq_standardParabolic {N : ℕ} (c : Composition N) :
    (blockUpperParabolic F c.blocksFun).comap (Units.map (reindexAlgEquiv F F
      (finCongr c.sum_blocksFun).symm).toMonoidHom) = standardParabolic c F := by
  have hb : ∀ k, (finSigmaFinEquiv.symm k).1 = c.index (finCongr c.sum_blocksFun k) := fun k => by
    obtain ⟨x, rfl⟩ := finSigmaFinEquiv.surjective k
    rw [Equiv.symm_apply_apply, finSigmaFinEquiv_blocksFun, Composition.index_embedding]
  ext g
  change ((g : Matrix (Fin N) (Fin N) F).submatrix (finCongr c.sum_blocksFun)
    (finCongr c.sum_blocksFun)).BlockTriangular (fun k => (finSigmaFinEquiv.symm k).1) ↔
      (g : Matrix (Fin N) (Fin N) F).BlockTriangular c.index
  rw [show (fun k => (finSigmaFinEquiv.symm k).1) = c.index ∘ finCongr c.sum_blocksFun from
    funext hb]
  refine ⟨fun h => ?_, fun h => h.submatrix⟩
  have := h.submatrix (f := (finCongr c.sum_blocksFun).symm)
  simp only [submatrix_submatrix, Function.comp_def, Equiv.apply_symm_apply] at this
  exact this

section Functors

variable [TopologicalSpace F] [IsTopologicalRing F] {V : Type*} [AddCommGroup V] [Module ℂ V]

/-- `Ψ⁻` is normalised: `g` acts on `V_V` by `δ^{-1/2}(ι g) τ(ι g)`. -/
theorem mirabolicPsiMinus_apply (p : ℕ) [LocallyCompactSpace (mirabolic F (Fin.last p))]
    (τ : Representation ℂ (mirabolic F (Fin.last p)) V) (g : GL (Fin p) F) :
    mirabolicPsiMinus p τ g = (((sqrtModularCharacter _)⁻¹ (mirabolicEmbedding F p g) : ℂˣ) : ℂ) •
      jacquetRep τ (mirabolicUnipotent F p) (mirabolicEmbedding F p g) :=
  rfl

/-- In `Ψ⁻ τ`, `V` acts trivially: `[τ(u)x] = [x]` for `u` in a compact open subgroup of `V`. -/
theorem mirabolicPsiMinus_unipotent (p : ℕ) [LocallyCompactSpace (mirabolic F (Fin.last p))]
    (τ : Representation ℂ (mirabolic F (Fin.last p)) V) (N₀ : Subgroup (mirabolicUnipotent F p))
    (hc : IsCompact (N₀ : Set (mirabolicUnipotent F p)))
    (ho : IsOpen (N₀ : Set (mirabolicUnipotent F p)))
    (u : mirabolicUnipotent F p) (hu : u ∈ N₀) (v : V) :
    mirabolicPsiMinus p τ 1 (Submodule.Quotient.mk (τ u v)) =
      mirabolicPsiMinus p τ 1 (Submodule.Quotient.mk v) := by
  simp only [map_one, Module.End.one_apply]
  exact (Submodule.Quotient.eq _).2
    (Submodule.mem_iSup_of_mem ⟨N₀, hc, ho⟩ (Submodule.subset_span ⟨u, hu, v, rfl⟩))

/-- `Ψ⁺` is normalised: `(Ψ⁺ρ)(g) = δ^{1/2}(g) ρ(π g)`. -/
theorem mirabolicPsiPlus_apply (p : ℕ) [LocallyCompactSpace (mirabolic F (Fin.last p))]
    (ρ : Representation ℂ (GL (Fin p) F) V) (g : mirabolic F (Fin.last p)) :
    mirabolicPsiPlus p ρ g =
      ((sqrtModularCharacter _ g : ℂˣ) : ℂ) • ρ (mirabolicProjection F p g) :=
  rfl

/-- In `Ψ⁺ρ`, `V` acts through `δ^{1/2}` only. -/
theorem mirabolicPsiPlus_unipotent (p : ℕ) [LocallyCompactSpace (mirabolic F (Fin.last p))]
    (ρ : Representation ℂ (GL (Fin p) F) V) (u : mirabolic F (Fin.last p))
    (hu : u ∈ mirabolicUnipotent F p) :
    mirabolicPsiPlus p ρ u = ((sqrtModularCharacter _ u : ℂˣ) : ℂ) • 1 := by
  rw [mirabolicPsiPlus_apply, MonoidHom.mem_ker.1 hu, map_one]

/-- `δ^{1/2}` is trivial on `V_{p+1}` (when `F` has a scalar `a ≠ 0, 1`): every `u ∈ V_{p+1}` is the
commutator `s w s⁻¹ w⁻¹` of `s = diag(a, …, a, 1)` and `w = 1 + (a - 1)⁻¹(u - 1)`. -/
theorem sqrtModularCharacter_mirabolicUnipotent
    (hF : ∃ a : F, a ≠ 0 ∧ a ≠ 1) (p : ℕ) [LocallyCompactSpace (mirabolic F (Fin.last p))]
    (u : mirabolic F (Fin.last p)) (hu : u ∈ mirabolicUnipotent F p) :
    sqrtModularCharacter (mirabolic F (Fin.last p)) u = 1 := by
  obtain ⟨a, ha0, ha1⟩ := hF
  set N : Matrix (Fin (p + 1)) (Fin (p + 1)) F :=
    ((u : GL (Fin (p + 1)) F) - 1 : Matrix (Fin (p + 1)) (Fin (p + 1)) F) with hNdef
  have hNN : N * N = 0 := mirabolicUnipotent_sub_one_sq p u hu
  have hN : ∀ i j, N i j = if j = Fin.last p ∧ i ≠ Fin.last p then
      ((u : GL (Fin (p + 1)) F) : Matrix (Fin (p + 1)) (Fin (p + 1)) F) i j else 0 :=
    mirabolicUnipotent_sub_one_apply p u hu
  have hM : ((u : GL (Fin (p + 1)) F) : Matrix (Fin (p + 1)) (Fin (p + 1)) F) = 1 + N := by
    rw [hNdef, add_sub_cancel]
  set d : Fin (p + 1) → F := fun i => if i = Fin.last p then 1 else a with hd
  have hDN : diagonal d * N = a • N := by
    ext i j
    rw [diagonal_mul, Matrix.smul_apply, smul_eq_mul, hN]
    by_cases h : j = Fin.last p ∧ i ≠ Fin.last p
    · simp [h, hd]
    · simp [h]
  have hND : N * diagonal d = N := by
    ext i j
    rw [mul_diagonal, hN]
    by_cases h : j = Fin.last p ∧ i ≠ Fin.last p
    · simp [h, hd]
    · simp [h]
  have hinv (c : F) : (1 + c • N) * (1 - c • N) = 1 := by
    simp only [Matrix.add_mul, Matrix.mul_sub, Matrix.one_mul, Matrix.mul_one, Matrix.smul_mul,
      Matrix.mul_smul, hNN, smul_zero, add_zero]
    abel
  have hinv' (c : F) : (1 - c • N) * (1 + c • N) = 1 := by
    simp only [Matrix.sub_mul, Matrix.mul_add, Matrix.one_mul, Matrix.mul_one, Matrix.smul_mul,
      Matrix.mul_smul, hNN, smul_zero]
    abel
  have hrow (c : F) (j : Fin (p + 1)) : (1 + c • N) (Fin.last p) j =
      (Pi.single (Fin.last p) (1 : F) : Fin (p + 1) → F) j := by
    rw [Matrix.add_apply, Matrix.smul_apply, hN]
    simp [Matrix.one_apply, Pi.single_apply, eq_comm]
  let w (c : F) : mirabolic F (Fin.last p) :=
    ⟨⟨1 + c • N, 1 - c • N, hinv c, hinv' c⟩, (mem_mirabolic F).2 (funext (hrow c))⟩
  let c : F := (a - 1)⁻¹
  have hca : c * a = 1 + c := by
    have : a - 1 ≠ 0 := sub_ne_zero.2 ha1
    simp only [c]
    field_simp
    ring
  let s := mirabolicEmbedding F p (scalar (Fin p) (Units.mk0 a ha0))
  have h1 : s * w c = w (c * a) * s := Subtype.ext (Units.ext (by
    simp only [Subgroup.coe_mul, Units.val_mul, s, w, mirabolicEmbedding_scalar_coe, Units.val_mk0]
    change diagonal d * (1 + c • N) = (1 + (c * a) • N) * diagonal d
    rw [Matrix.mul_add, Matrix.add_mul, Matrix.mul_smul, Matrix.smul_mul, Matrix.mul_one,
      Matrix.one_mul, hDN, hND, smul_smul]))
  have h2 : u * w c = w (c * a) := Subtype.ext (Units.ext (by
    simp only [Subgroup.coe_mul, Units.val_mul, w]
    rw [hM, hca]
    simp only [Matrix.add_mul, Matrix.mul_add, Matrix.mul_smul, hNN, add_zero,
      Matrix.one_mul, Matrix.mul_one, add_smul, one_smul]
    abel))
  have hu' : u = s * w c * s⁻¹ * (w c)⁻¹ := by
    rw [h1, mul_inv_cancel_right, eq_mul_inv_iff_mul_eq, h2]
  rw [hu', map_mul, map_mul, map_mul, map_inv, map_inv, mul_right_comm (_ * _),
    mul_inv_cancel_right, mul_inv_cancel]

/-- `V_{p+1}` acts trivially on `Ψ⁺ρ` (when `F` has a scalar `a ≠ 0, 1`): `δ^{1/2}(u) = 1`. -/
theorem mirabolicPsiPlus_unipotent_eq_one (hF : ∃ a : F, a ≠ 0 ∧ a ≠ 1) (p : ℕ)
    [LocallyCompactSpace (mirabolic F (Fin.last p))] (ρ : Representation ℂ (GL (Fin p) F) V)
    (u : mirabolic F (Fin.last p)) (hu : u ∈ mirabolicUnipotent F p) :
    mirabolicPsiPlus p ρ u = 1 := by
  rw [mirabolicPsiPlus_unipotent p ρ u hu, sqrtModularCharacter_mirabolicUnipotent hF p u hu,
    Units.val_one, one_smul]

/-- `V_{p+2}` acts on `Φ⁻τ` through `θ`: `[τ(u)x] = θ(u)[x]` for `u` in a compact open subgroup
of `V_{p+2}`. -/
theorem mirabolicPhiMinus_theta (ψ : AddChar F ℂ) (p : ℕ)
    [LocallyCompactSpace (mirabolic F (Fin.last (p + 1)))]
    (τ : Representation ℂ (mirabolic F (Fin.last (p + 1))) V)
    (N₀ : Subgroup ((mirabolicUnipotent F (p + 1)).subgroupOf (mirabolicThetaDomain F p)))
    (hc : IsCompact
      (N₀ : Set ((mirabolicUnipotent F (p + 1)).subgroupOf (mirabolicThetaDomain F p))))
    (ho : IsOpen
      (N₀ : Set ((mirabolicUnipotent F (p + 1)).subgroupOf (mirabolicThetaDomain F p))))
    (u : (mirabolicUnipotent F (p + 1)).subgroupOf (mirabolicThetaDomain F p)) (hu : u ∈ N₀)
    (x : V) :
    mirabolicPhiMinus ψ p τ 1 (Submodule.Quotient.mk (τ u.1.1 x)) =
      ((mirabolicThetaExt F ψ p u.1 : ℂˣ) : ℂ) •
        mirabolicPhiMinus ψ p τ 1 (Submodule.Quotient.mk x) := by
  simp only [map_one, Module.End.one_apply]
  rw [← Submodule.Quotient.mk_smul, Submodule.Quotient.eq]
  refine Submodule.mem_iSup_of_mem ⟨N₀, hc, ho⟩ (Submodule.subset_span
    ⟨u, hu, ((mirabolicThetaExt F ψ p u.1 : ℂˣ) : ℂ) • x, ?_⟩)
  simp only [MonoidHom.coe_comp, Subgroup.coe_subtype, Function.comp_apply, twist_apply,
    LinearMap.smul_apply, map_smul, smul_smul, MonoidHom.inv_apply]
  rw [Units.mul_inv, one_smul]

/-- `Φ⁻` is normalised by the modular character of `P_{p+2}`: `m ∈ P_{p+1}` acts on the class of `x`
by `δ^{-1/2}(diag(m, 1)) τ(diag(m, 1))`. -/
theorem mirabolicPhiMinus_apply (ψ : AddChar F ℂ) (p : ℕ)
    [LocallyCompactSpace (mirabolic F (Fin.last (p + 1)))]
    (τ : Representation ℂ (mirabolic F (Fin.last (p + 1))) V) (m : mirabolic F (Fin.last p))
    (x : V) {c : ℂ}
    (hc : ((sqrtModularCharacter _ (mirabolicEmbedding F (p + 1) m) : ℂˣ) : ℂ) = c) :
    mirabolicPhiMinus ψ p τ m (Submodule.Quotient.mk x) =
      c⁻¹ • Submodule.Quotient.mk (τ (mirabolicEmbedding F (p + 1) m) x) := by
  simp only [mirabolicPhiMinus, MonoidHom.comp_apply, twist_apply, LinearMap.smul_apply, jacquetRep]
  refine congrArg₂ (· • ·) ?_ (congrArg Submodule.Quotient.mk ?_)
  · rw [MonoidHom.mul_apply, mirabolicThetaExt_domainEmbedding, one_mul, ← hc]
    exact Units.val_inv_eq_inv_val _
  · rw [twist_apply, MonoidHom.inv_apply, mirabolicThetaExt_domainEmbedding, inv_one, Units.val_one,
      one_smul]
    rfl

/-- This modular character is the modulus of `V_{p+2}` alone: `Φ⁻τ(m)` is `mod(m)^{-1/2}` times
`τ(diag(m, 1))`, where `m ∈ P_{p+1}` scales the Haar measure of the columns `F^{p+1} = V_{p+2}` by
`mod(m)`. -/
theorem mirabolicPhiMinus_apply_modulus [T1Space F] [LocallyCompactSpace F]
    [SecondCountableTopology F] [MeasurableSpace F] [BorelSpace F] (ψ : AddChar F ℂ) (p : ℕ)
    [LocallyCompactSpace (mirabolic F (Fin.last (p + 1)))]
    (τ : Representation ℂ (mirabolic F (Fin.last (p + 1))) V) (m : mirabolic F (Fin.last p))
    (x : V) :
    mirabolicPhiMinus ψ p τ m (Submodule.Quotient.mk x) =
      ((NNReal.sqrt (MeasureTheory.addEquivAddHaarChar (MirabolicModulus.onColumns m.1)) : ℝ) :
        ℂ)⁻¹ • Submodule.Quotient.mk (τ (mirabolicEmbedding F (p + 1) m) x) :=
  mirabolicPhiMinus_apply ψ p τ m x <| by
    rw [← MirabolicModulus.modularCharacter_mirabolicEmbedding (F := F) (p := p + 1) m.1]
    rfl

/-- Elements of `Φ⁺ρ` satisfy `f(hx) = δ^{1/2}(h) θ(h) ρ(π h) f(x)` for `h ∈ H`. -/
theorem mirabolicPhiPlus_apply_mul (ψ : AddChar F ℂ) (p : ℕ)
    [LocallyCompactSpace (mirabolic F (Fin.last (p + 1)))]
    (ρ : Representation ℂ (mirabolic F (Fin.last p)) V) (g : mirabolic F (Fin.last (p + 1))) (f)
    (h : mirabolicThetaDomain F p) (x : mirabolic F (Fin.last (p + 1))) :
    (mirabolicPhiPlus ψ p ρ g f).1 (h * x) =
      (((mirabolicThetaExt F ψ p h : ℂˣ) : ℂ) * ((sqrtModularCharacter _ h.1 : ℂˣ) : ℂ)) •
        ρ ⟨mirabolicProjection F (p + 1) h.1, h.2⟩ ((mirabolicPhiPlus ψ p ρ g f).1 x) := by
  rw [(mirabolicPhiPlus ψ p ρ g f).2.1 h x]
  rfl

variable {V' : Type*} [AddCommGroup V'] [Module ℂ V']

/-- `Ψ⁻T` is the map `T` induces on coinvariants: `[x] ↦ [T x]`. -/
theorem mirabolicPsiMinusMap_mk (p : ℕ) [LocallyCompactSpace (mirabolic F (Fin.last p))]
    {τ : Representation ℂ (mirabolic F (Fin.last p)) V}
    {τ' : Representation ℂ (mirabolic F (Fin.last p)) V'} (T : τ.IntertwiningMap τ') (x : V) :
    mirabolicPsiMinusMap p T (Submodule.Quotient.mk x) = Submodule.Quotient.mk (T x) :=
  rfl

/-- `Φ⁻T` is the map `T` induces on `V/V(V, θ)`: `[x] ↦ [T x]`. -/
theorem mirabolicPhiMinusMap_mk (ψ : AddChar F ℂ) (p : ℕ)
    [LocallyCompactSpace (mirabolic F (Fin.last (p + 1)))]
    {τ : Representation ℂ (mirabolic F (Fin.last (p + 1))) V}
    {τ' : Representation ℂ (mirabolic F (Fin.last (p + 1))) V'} (T : τ.IntertwiningMap τ') (x : V) :
    mirabolicPhiMinusMap ψ p T (Submodule.Quotient.mk x) = Submodule.Quotient.mk (T x) :=
  rfl

/-- `Ψ⁺T = T` on the underlying spaces. -/
theorem mirabolicPsiPlusMap_apply (p : ℕ) [LocallyCompactSpace (mirabolic F (Fin.last p))]
    {ρ : Representation ℂ (GL (Fin p) F) V} {ρ' : Representation ℂ (GL (Fin p) F) V'}
    (T : ρ.IntertwiningMap ρ') (x : V) : mirabolicPsiPlusMap p T x = T x :=
  rfl

/-- `Φ⁺T` is post-composition: `(Φ⁺T f)(x) = T(f(x))`. -/
theorem mirabolicPhiPlusMap_apply (ψ : AddChar F ℂ) (p : ℕ)
    [LocallyCompactSpace (mirabolic F (Fin.last (p + 1)))]
    {ρ : Representation ℂ (mirabolic F (Fin.last p)) V}
    {ρ' : Representation ℂ (mirabolic F (Fin.last p)) V'} (T : ρ.IntertwiningMap ρ') (f)
    (x : mirabolic F (Fin.last (p + 1))) : (mirabolicPhiPlusMap ψ p T f).1 x = T (f.1 x) :=
  rfl

/-- Elements of `ρ₁ × ⋯ × ρ_r` satisfy `f(qx) = δ^{1/2}(q) (⊗ρ_i)(Levi q) f(x)` for `q ∈ P`. -/
theorem bernsteinZelevinskyProduct_apply_mul {r : ℕ} (n : Fin r → ℕ) {W : Fin r → Type*}
    [∀ i, AddCommGroup (W i)] [∀ i, Module ℂ (W i)]
    (ρ : ∀ i, Representation ℂ (GL (Fin (n i)) F) (W i))
    [LocallyCompactSpace (blockUpperParabolic F n)] (g : GL (Fin (∑ i, n i)) F) (f)
    (q : blockUpperParabolic F n) (x : GL (Fin (∑ i, n i)) F) :
    (bernsteinZelevinskyProduct n ρ g f).1 (q * x) =
      ((sqrtModularCharacter _ q : ℂˣ) : ℂ) •
        externalPiTensor ρ (blockLeviProjection F n q)
          ((bernsteinZelevinskyProduct n ρ g f).1 x) := by
  rw [smoothInductionSpace_apply_mul _ _ _ (bernsteinZelevinskyProduct n ρ g f).2 q x]
  rfl

/-- `(ρ₁ ⊗ ⋯ ⊗ ρ_r)(g)(⊗ v_i) = ⊗ ρ_i(g_i) v_i`. -/
theorem externalPiTensor_tprod {ι : Type*} {G : ι → Type*} [∀ i, Group (G i)] {W : ι → Type*}
    [∀ i, AddCommGroup (W i)] [∀ i, Module ℂ (W i)] (ρ : ∀ i, Representation ℂ (G i) (W i))
    (g : ∀ i, G i) (v : ∀ i, W i) :
    externalPiTensor ρ g (PiTensorProduct.tprod ℂ v) =
      PiTensorProduct.tprod ℂ fun i => ρ i (g i) (v i) :=
  PiTensorProduct.map_tprod _ v

/-- `ρ₁ ⊗ ⋯ ⊗ ρ_r` is Mathlib's `PiTensorProduct.mapMonoidHom` of the factors. -/
theorem externalPiTensor_eq_mapMonoidHom {ι : Type*} {G : ι → Type*} [∀ i, Group (G i)]
    {W : ι → Type*} [∀ i, AddCommGroup (W i)] [∀ i, Module ℂ (W i)]
    (ρ : ∀ i, Representation ℂ (G i) (W i)) (g : ∀ i, G i) :
    externalPiTensor ρ g = PiTensorProduct.mapMonoidHom fun i => ρ i (g i) :=
  rfl

end Functors

section Derivatives

variable [TopologicalSpace F] [IsTopologicalRing F]
  [∀ p, LocallyCompactSpace (mirabolic F (Fin.last p))] (ψ : AddChar F ℂ)

/-- `(Φ⁻)^0 = id`. -/
theorem mirabolicPhiMinusIter_zero (m : ℕ) (τ : Rep.{u} ℂ (mirabolic F (Fin.last (m + 0)))) :
    Rep.mirabolicPhiMinusIter ψ m 0 τ = τ :=
  rfl

/-- `(Φ⁻)^1 = Φ⁻` with the character `θ` of `ψ`. -/
theorem mirabolicPhiMinusIter_one (m : ℕ) (τ : Rep.{u} ℂ (mirabolic F (Fin.last (m + 1)))) :
    Rep.mirabolicPhiMinusIter ψ m 1 τ = Rep.of (mirabolicPhiMinus ψ m τ.ρ) :=
  rfl

/-- The first derivative is `Ψ⁻`: `τ^{(1)} = Ψ⁻ τ` (the normalised `r_{V,1}`). -/
theorem bernsteinZelevinskyDerivative_zero (m : ℕ)
    (τ : Rep.{u} ℂ (mirabolic F (Fin.last (m + 0)))) :
    Rep.bernsteinZelevinskyDerivative ψ m 0 τ = Rep.of (mirabolicPsiMinus m τ.ρ) :=
  rfl

/-- The second derivative is `τ^{(2)} = Ψ⁻Φ⁻τ`. -/
theorem bernsteinZelevinskyDerivative_one (m : ℕ)
    (τ : Rep.{u} ℂ (mirabolic F (Fin.last (m + 1)))) :
    Rep.bernsteinZelevinskyDerivative ψ m 1 τ =
      Rep.of (mirabolicPsiMinus m (mirabolicPhiMinus ψ m τ.ρ)) :=
  rfl

/-- `π^{(0)} = π`. -/
theorem bernsteinZelevinskyDerivativeGL_zero (m : ℕ) (π : Rep.{u} ℂ (GL (Fin (m + 0)) F)) :
    Rep.bernsteinZelevinskyDerivativeGL ψ m 0 π = π :=
  rfl

/-- `π^{(1)} = Ψ⁻(π|_{P})`. -/
theorem bernsteinZelevinskyDerivativeGL_one (m : ℕ) (π : Rep.{u} ℂ (GL (Fin (m + 1)) F)) :
    Rep.bernsteinZelevinskyDerivativeGL ψ m 1 π =
      Rep.of (mirabolicPsiMinus m (π.ρ.comp (mirabolic F (Fin.last m)).subtype)) :=
  rfl

/-- `P_1 = {e}`, so `τ^{(1)} = Ψ⁻τ` for `τ ∈ Rep P_1` has carrier `V/0`: `[x] = 0 ↔ x = 0`. -/
theorem bernsteinZelevinskyDerivative_mirabolic_one (τ : Rep.{u} ℂ (mirabolic F (Fin.last (0 + 0))))
    (x : τ) :
    (Submodule.Quotient.mk x : Rep.bernsteinZelevinskyDerivative ψ 0 0 τ) = 0 ↔ x = 0 := by
  change (Submodule.Quotient.mk x :
    τ ⧸ degenerateSubspace (τ.ρ.comp (mirabolicUnipotent F 0).subtype)) = 0 ↔ x = 0
  rw [Submodule.Quotient.mk_eq_zero, degenerateSubspace_eq_bot_of_forall, Submodule.mem_bot]
  intro n v
  have h1 : (n : mirabolic F (Fin.last 0)) = 1 := Subtype.ext (Subgroup.mem_bot.1
    (by rw [← mirabolic_one_eq_bot]; exact (n : mirabolic F (Fin.last 0)).2))
  simp only [MonoidHom.coe_comp, Subgroup.coe_subtype, Function.comp_apply]
  erw [h1, map_one, Module.End.one_apply]

/-- The trivial representation of `P_2` has `1^{(1)} ≠ 0` (`V_2` acts trivially: `1^{(1)} = ℂ`). -/
theorem bernsteinZelevinskyDerivative_trivial_one_nontrivial :
    Nontrivial (Rep.bernsteinZelevinskyDerivative ψ 1 0
      (Rep.trivial ℂ (mirabolic F (Fin.last (1 + 0))) ℂ)) := by
  have h0 : (Submodule.Quotient.mk (1 : ℂ) :
      ℂ ⧸ degenerateSubspace ((Representation.trivial ℂ (mirabolic F (Fin.last 1)) ℂ).comp
        (mirabolicUnipotent F 1).subtype)) ≠ 0 := by
    rw [Ne, Submodule.Quotient.mk_eq_zero, degenerateSubspace_eq_bot_of_forall _ fun _ _ => rfl,
      Submodule.mem_bot]
    exact one_ne_zero
  exact ⟨_, 0, h0⟩

/-- The trivial representation of `G_2` has `1^{(1)} ≠ 0` (`1^{(1)} = (1|_{P_2})^{(1)} = ℂ`). -/
theorem bernsteinZelevinskyDerivativeGL_trivial_one_nontrivial :
    Nontrivial (Rep.bernsteinZelevinskyDerivativeGL ψ 1 1
      (Rep.trivial ℂ (GL (Fin (1 + 1)) F) ℂ)) := by
  have h0 : (Submodule.Quotient.mk (1 : ℂ) :
      ℂ ⧸ degenerateSubspace (((Representation.trivial ℂ (GL (Fin 2) F) ℂ).comp
        (mirabolic F (Fin.last 1)).subtype).comp (mirabolicUnipotent F 1).subtype)) ≠ 0 := by
    rw [Ne, Submodule.Quotient.mk_eq_zero, degenerateSubspace_eq_bot_of_forall _ fun _ _ => rfl,
      Submodule.mem_bot]
    exact one_ne_zero
  exact ⟨_, 0, h0⟩

/-- The only derivative of the trivial representation of `P_1` is its first, and it is highest. -/
theorem isHighestDerivative_trivial_one :
    Rep.IsHighestDerivative ψ 0 (Rep.trivial ℂ (mirabolic F (Fin.last 0)) ℂ) 0 := by
  refine ⟨le_rfl, ⟨Submodule.Quotient.mk (1 : ℂ), 0, fun h => one_ne_zero
    ((bernsteinZelevinskyDerivative_mirabolic_one ψ (Rep.trivial ℂ _ ℂ) 1).1 h)⟩,
    fun j' h' hj => absurd (hj.trans_le h') (lt_irrefl 0)⟩

end Derivatives

section FiniteField

variable [Finite F] [TopologicalSpace F] [DiscreteTopology F] (ψ : AddChar F ℂ)

/-- Over a discrete finite field, `ψ ≠ 1`: `Φ⁻τ = 0` when `V_2` acts trivially on
`τ ∈ Rep P_2` (`V(V_2, θ)` is everything, as `θ ≠ 1` on the compact open `V_2`). -/
theorem mirabolicPhiMinus_subsingleton (hψ : ψ ≠ 1) {W : Type*} [AddCommGroup W] [Module ℂ W]
    (τ : Representation ℂ (mirabolic F (Fin.last 1)) W)
    (hτ : ∀ u ∈ mirabolicUnipotent F 1, τ u = 1) :
    Subsingleton (Rep.of (mirabolicPhiMinus ψ 0 τ)) := by
  obtain ⟨c, hc⟩ := AddChar.ne_one_iff.1 hψ
  let u : (mirabolicUnipotent F 1).subgroupOf (mirabolicThetaDomain F 0) :=
    ⟨⟨⟨unipotentTwo c, unipotentTwo_mem_mirabolic c⟩,
      mirabolicUnipotent_le_thetaDomain 0 (unipotentTwo_mem_mirabolicUnipotent c)⟩,
      unipotentTwo_mem_mirabolicUnipotent c⟩
  have hθ : ((mirabolicThetaExt F ψ 0 u.1 : ℂˣ) : ℂ) = ψ c := rfl
  have hne : ((mirabolicThetaExt F ψ 0 u.1 : ℂˣ)⁻¹ : ℂ) - 1 ≠ 0 := by
    rw [hθ, sub_ne_zero]
    exact fun h => hc (inv_eq_one.1 h)
  have hall : ∀ x : W, x ∈ degenerateSubspace ((twist (τ.comp (mirabolicThetaDomain F 0).subtype)
      (mirabolicThetaExt F ψ 0)⁻¹).comp
        ((mirabolicUnipotent F 1).subgroupOf (mirabolicThetaDomain F 0)).subtype) := fun x =>
    Submodule.mem_iSup_of_mem ⟨⊤, (Set.toFinite _).isCompact, isOpen_discrete _⟩
      (Submodule.subset_span ⟨u, Subgroup.mem_top u,
        ((((mirabolicThetaExt F ψ 0 u.1 : ℂˣ)⁻¹ : ℂ) - 1)⁻¹) • x, by
          simp only [MonoidHom.coe_comp, Subgroup.coe_subtype, Function.comp_apply, twist_apply,
            MonoidHom.inv_apply, LinearMap.smul_apply, Units.val_inv_eq_inv_val]
          rw [hτ _ (Subgroup.mem_subgroupOf.1 u.2), Module.End.one_apply, smul_smul, ← sub_smul,
            ← sub_one_mul, mul_inv_cancel₀ hne, one_smul]⟩)
  exact ⟨fun a b => by
    obtain ⟨a, rfl⟩ := Submodule.mkQ_surjective _ a
    obtain ⟨b, rfl⟩ := Submodule.mkQ_surjective _ b
    exact (Submodule.Quotient.eq _).2 (hall _)⟩

/-- Over a discrete finite field, `ψ ≠ 1`: the trivial representation of `P_2` has `1^{(2)} = 0`. -/
theorem bernsteinZelevinskyDerivative_trivial_two_subsingleton (hψ : ψ ≠ 1) :
    Subsingleton (Rep.bernsteinZelevinskyDerivative ψ 0 1
      (Rep.trivial ℂ (mirabolic F (Fin.last (0 + 1))) ℂ)) :=
  @subsingleton_quotient _ _ _
    (mirabolicPhiMinus_subsingleton ψ hψ (Representation.trivial ℂ _ ℂ) fun _ _ => rfl) _

/-- Over a discrete finite field, `ψ ≠ 1`: the trivial representation of `G_2` has `1^{(2)} = 0`. -/
theorem bernsteinZelevinskyDerivativeGL_trivial_two_subsingleton (hψ : ψ ≠ 1) :
    Subsingleton
      (Rep.bernsteinZelevinskyDerivativeGL ψ 0 2 (Rep.trivial ℂ (GL (Fin (0 + 2)) F) ℂ)) :=
  @subsingleton_quotient _ _ _ (mirabolicPhiMinus_subsingleton ψ hψ
    ((Representation.trivial ℂ (GL (Fin 2) F) ℂ).comp (mirabolic F (Fin.last 1)).subtype)
    fun _ _ => rfl) _

/-- Over a discrete finite field, `ψ ≠ 1`: the first derivative is the highest derivative of the
trivial representation of `P_2` (`1^{(1)} ≠ 0`, `1^{(2)} = 0`). -/
theorem isHighestDerivative_trivial_two (hψ : ψ ≠ 1) :
    Rep.IsHighestDerivative ψ 1 (Rep.trivial ℂ (mirabolic F (Fin.last 1)) ℂ) 0 := by
  refine ⟨zero_le_one, bernsteinZelevinskyDerivative_trivial_one_nontrivial ψ, fun j' h' hj => ?_⟩
  obtain rfl : j' = 1 := by omega
  exact bernsteinZelevinskyDerivative_trivial_two_subsingleton ψ hψ

end FiniteField

end GLnDerivativeSanity

