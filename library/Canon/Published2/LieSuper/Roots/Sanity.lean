/-
Tests for weight spaces, split Cartan subalgebras and roots of a Lie superalgebra.
-/
import Canon.Lemmas.Links2.LieSuper.DualForm
import Canon.Lemmas.Links2.LieSuper.Leibniz
import Canon.Lemmas.Links2.LieSuper.OspOneTwo
import Canon.Lemmas.LieSuper.SmallExamples
import Canon.Published2.LieSuper.OfLieAlgebra
import Canon.Published2.LieSuper.Roots

/-!
# Tests for the roots of a Lie superalgebra

The Lie superalgebra `osp(1|2)` has the even roots `±2δ` and the odd roots `±δ`.  For a Lie algebra,
viewed as a Lie superalgebra, the notions are those of the Lie algebra.
-/

namespace Published2.LieSuper.RootsSanity

open Module

section Osp

/-- The weight spaces of the line spanned by `h`. -/
theorem mem_weightSpace_osp {c : ℚ} {v : Fin 5 → ℚ} :
    v ∈ weightSpace (ospOneTwo ℚ) (ospCartan ℚ) (ospWeight c) ↔
      c * v 0 = 0 ∧ (c - 2) * v 1 = 0 ∧ (c + 2) * v 2 = 0 ∧ (c - 1) * v 3 = 0 ∧
        (c + 1) * v 4 = 0 := by
  have h1 : v ∈ weightSpace (ospOneTwo ℚ) (ospCartan ℚ) (ospWeight c) ↔
      (ospOneTwo ℚ).bracket (ospH ℚ) v = c • v := by
    simp only [weightSpace, Submodule.mem_iInf, End.mem_eigenspace_iff]
    refine ⟨fun h => ?_, fun h x => ?_⟩
    · simpa [ospWeight_ospH] using h (ospH ℚ)
    · rw [eq_smul_ospH x, Submodule.coe_smul, map_smul, LinearMap.smul_apply, h, map_smul,
        smul_assoc]
      simp [ospWeight_ospH]
  rw [h1, ospH_bracket, funext_iff, Fin.forall_fin_succ, Fin.forall_fin_succ, Fin.forall_fin_succ,
    Fin.forall_fin_succ, Fin.forall_fin_one]
  change 0 = c * v 0 ∧ 2 * v 1 = c * v 1 ∧ -(2 * v 2) = c * v 2 ∧ v 3 = c * v 3 ∧ -v 4 = c * v 4 ↔ _
  constructor <;> rintro ⟨h0, h1, h2, h3, h4⟩ <;> refine ⟨?_, ?_, ?_, ?_, ?_⟩ <;> linarith

/-- **Example.** The line spanned by `h` is a split Cartan subalgebra of `osp(1|2)`. -/
theorem isSplitCartan_osp : IsSplitCartan (ospOneTwo ℚ) (ospCartan ℚ) := by
  constructor
  · ext v
    rw [Submodule.mem_inf, ← ospWeight_zero, mem_weightSpace_osp]
    constructor
    · rintro ⟨⟨-, h1, h2, -⟩, h3, h4⟩
      exact ⟨by linarith, by linarith, h3, h4⟩
    · rintro ⟨h1, h2, h3, h4⟩
      exact ⟨⟨by simp, by simp [h1], by simp [h2], by simp [h3], by simp [h4]⟩, h3, h4⟩
  · refine eq_top_iff.2 fun v _ => ?_
    have hv : v = ![v 0, 0, 0, 0, 0] + ![0, v 1, 0, 0, 0] + ![0, 0, v 2, 0, 0] +
        ![0, 0, 0, v 3, 0] + ![0, 0, 0, 0, v 4] := by
      ext k
      fin_cases k <;> simp
    rw [hv]
    refine add_mem (add_mem (add_mem (add_mem ?_ ?_) ?_) ?_) ?_
    · exact Submodule.mem_iSup_of_mem (ospWeight 0) (mem_weightSpace_osp.2 (by simp))
    · exact Submodule.mem_iSup_of_mem (ospWeight 2) (mem_weightSpace_osp.2 (by simp))
    · exact Submodule.mem_iSup_of_mem (ospWeight (-2)) (mem_weightSpace_osp.2 (by simp))
    · exact Submodule.mem_iSup_of_mem (ospWeight 1) (mem_weightSpace_osp.2 (by simp))
    · exact Submodule.mem_iSup_of_mem (ospWeight (-1)) (mem_weightSpace_osp.2 (by simp))

/-- **Value.** The even roots of `osp(1|2)` are `2δ` and `-2δ`. -/
theorem roots_osp_zero : roots (ospOneTwo ℚ) (ospCartan ℚ) 0 = {ospWeight 2, ospWeight (-2)} := by
  ext α
  obtain ⟨c, rfl⟩ : ∃ c, α = ospWeight c := ⟨_, eq_ospWeight α⟩
  rw [Set.mem_insert_iff, Set.mem_singleton_iff, ospWeight_injective.eq_iff,
    ospWeight_injective.eq_iff]
  constructor
  · rintro ⟨hc, hv⟩
    obtain ⟨v, hv, hv0⟩ := (Submodule.ne_bot_iff _).1 hv
    obtain ⟨hv1, h3, h4⟩ := Submodule.mem_inf.1 hv
    obtain ⟨h0, h1, h2, -⟩ := mem_weightSpace_osp.1 hv1
    have hc' : c ≠ 0 := fun h => hc (by rw [h, ospWeight_zero])
    by_contra! h
    refine hv0 (funext fun k => ?_)
    have e0 := (mul_eq_zero.1 h0).resolve_left hc'
    have e1 := (mul_eq_zero.1 h1).resolve_left (sub_ne_zero.2 h.1)
    have e2 := (mul_eq_zero.1 h2).resolve_left fun h' => h.2 (by linarith)
    fin_cases k
    exacts [e0, e1, e2, h3, h4]
  · rintro (rfl | rfl)
    · exact ⟨fun h => by simpa using ospWeight_injective (h.trans ospWeight_zero.symm),
        (Submodule.ne_bot_iff _).2 ⟨![0, 1, 0, 0, 0], ⟨mem_weightSpace_osp.2 (by simp), by
          exact ⟨rfl, rfl⟩⟩, fun h => one_ne_zero (congrFun h 1)⟩⟩
    · exact ⟨fun h => by simpa using ospWeight_injective (h.trans ospWeight_zero.symm),
        (Submodule.ne_bot_iff _).2 ⟨![0, 0, 1, 0, 0], ⟨mem_weightSpace_osp.2 (by simp), by
          exact ⟨rfl, rfl⟩⟩, fun h => one_ne_zero (congrFun h 2)⟩⟩

/-- **Value.** The odd roots of `osp(1|2)` are `δ` and `-δ`. -/
theorem roots_osp_one : roots (ospOneTwo ℚ) (ospCartan ℚ) 1 = {ospWeight 1, ospWeight (-1)} := by
  ext α
  obtain ⟨c, rfl⟩ : ∃ c, α = ospWeight c := ⟨_, eq_ospWeight α⟩
  rw [Set.mem_insert_iff, Set.mem_singleton_iff, ospWeight_injective.eq_iff,
    ospWeight_injective.eq_iff]
  constructor
  · rintro ⟨-, hv⟩
    obtain ⟨v, hv, hv0⟩ := (Submodule.ne_bot_iff _).1 hv
    obtain ⟨hv1, h0, h1, h2⟩ := Submodule.mem_inf.1 hv
    obtain ⟨-, -, -, h3, h4⟩ := mem_weightSpace_osp.1 hv1
    by_contra! h
    refine hv0 (funext fun k => ?_)
    have e3 := (mul_eq_zero.1 h3).resolve_left (sub_ne_zero.2 h.1)
    have e4 := (mul_eq_zero.1 h4).resolve_left fun h' => h.2 (by linarith)
    fin_cases k
    exacts [h0, h1, h2, e3, e4]
  · rintro (rfl | rfl)
    · exact ⟨fun h => by simpa using ospWeight_injective (h.trans ospWeight_zero.symm),
        (Submodule.ne_bot_iff _).2 ⟨![0, 0, 0, 1, 0], ⟨mem_weightSpace_osp.2 (by simp), by
          exact ⟨rfl, rfl, rfl⟩⟩, fun h => one_ne_zero (congrFun h 3)⟩⟩
    · exact ⟨fun h => by simpa using ospWeight_injective (h.trans ospWeight_zero.symm),
        (Submodule.ne_bot_iff _).2 ⟨![0, 0, 0, 0, 1], ⟨mem_weightSpace_osp.2 (by simp), by
          exact ⟨rfl, rfl, rfl⟩⟩, fun h => one_ne_zero (congrFun h 4)⟩⟩

/-- **Non-example.** The zero subspace is not a split Cartan subalgebra of `osp(1|2)`: everything
commutes with it. -/
theorem not_isSplitCartan_bot : ¬ IsSplitCartan (ospOneTwo ℚ) ⊥ := by
  intro h
  have h1 : ![(1 : ℚ), 0, 0, 0, 0] ∈ (⊥ : Submodule ℚ (Fin 5 → ℚ)) := by
    rw [← h.1]
    refine ⟨(Submodule.mem_iInf _).2 fun x => End.mem_eigenspace_iff.2 ?_, rfl, rfl⟩
    rw [(Submodule.mem_bot ℚ).1 x.2]
    simp
  exact one_ne_zero (congrFun ((Submodule.mem_bot ℚ).1 h1) 0)

/-- The line in `osp(1|2)` spanned by `e`. -/
def nilpotentLine : Submodule ℚ (Fin 5 → ℚ) where
  carrier := {v | v 0 = 0 ∧ v 2 = 0 ∧ v 3 = 0 ∧ v 4 = 0}
  add_mem' := fun hv hw => by simp_all
  zero_mem' := by simp
  smul_mem' := fun c v hv => by simp_all

/-- **Non-example.** The line spanned by `e` is not a split Cartan subalgebra of `osp(1|2)`: it
contains all even elements that commute with it, but it does not act diagonalisably. -/
theorem not_isSplitCartan_nilpotentLine : ¬ IsSplitCartan (ospOneTwo ℚ) nilpotentLine := by
  intro h
  have h1 : ⨆ α, weightSpace (ospOneTwo ℚ) nilpotentLine α ≤
      LinearMap.ker ((ospOneTwo ℚ).bracket ![0, 1, 0, 0, 0]) := by
    refine iSup_le fun α v hv => ?_
    have h2 := End.mem_eigenspace_iff.1
      ((Submodule.mem_iInf _).1 hv ⟨![0, 1, 0, 0, 0], rfl, rfl, rfl, rfl⟩)
    generalize α _ = c at h2
    have h3 : (ospOneTwo ℚ).bracket ![0, 1, 0, 0, 0] v = ![v 2, -(2 * v 0), 0, v 4, 0] := by
      ext i
      fin_cases i <;> simp [ospOneTwo, LieSuperalgebraB.Witness.ospBracket_apply,
        LieSuperalgebraB.Witness.ospBr]
    rw [h3] at h2
    rw [LinearMap.mem_ker, h3]
    have e0 : v 2 = c * v 0 := congrFun h2 0
    have e2 : 0 = c * v 2 := congrFun h2 2
    have e1 : -(2 * v 0) = c * v 1 := congrFun h2 1
    have e3 : v 4 = c * v 3 := congrFun h2 3
    have e4 : 0 = c * v 4 := congrFun h2 4
    rcases eq_or_ne c 0 with rfl | hc
    · ext i
      fin_cases i <;> simp <;> linarith
    · have f2 := (mul_eq_zero.1 e2.symm).resolve_left hc
      have f4 := (mul_eq_zero.1 e4.symm).resolve_left hc
      have f0 := (mul_eq_zero.1 (e0.symm.trans f2)).resolve_left hc
      ext i
      fin_cases i <;> simp [f2, f4, f0]
  rw [h.2] at h1
  have h2 := LinearMap.mem_ker.1 (h1 (Submodule.mem_top (x := ![0, 0, 0, 0, 1])))
  have h3 := congrFun h2 3
  simp [ospOneTwo, LieSuperalgebraB.Witness.ospBracket_apply, LieSuperalgebraB.Witness.ospBr] at h3

/-- **Example.** In the abelian Lie superalgebra with one even and one odd basis vector the even
part is a split Cartan subalgebra, although it commutes with the odd part as well. -/
theorem isSplitCartan_superLine :
    IsSplitCartan LieSuperalgebraB.Witness.superLine
      (LieSuperalgebraB.Witness.superLine.part 0) := by
  have h : weightSpace LieSuperalgebraB.Witness.superLine
      (LieSuperalgebraB.Witness.superLine.part 0) 0 =
      ⊤ := eq_top_iff.2 fun v _ => (Submodule.mem_iInf _).2 fun x => End.mem_eigenspace_iff.2
    (zero_smul ℚ v).symm
  exact ⟨by rw [h, top_inf_eq], eq_top_iff.2 (h.ge.trans (le_iSup _ _))⟩

end Osp

section LieAlgebra

variable {K L : Type*} [Field K] [LieRing L] [LieAlgebra K L]

/-- A diagonalisable linear map is zero on the vectors that a power of it kills. -/
theorem apply_eq_zero_of_pow {f : End K L} (hf : ⨆ μ, f.eigenspace μ = ⊤) {x : L} {n : ℕ}
    (hx : (f ^ n) x = 0) : f x = 0 := by
  have hle : ∀ μ, f.eigenspace μ ≤ f.maxGenEigenspace μ := fun μ =>
    End.genEigenspace_le_maximal f μ 1
  have h1 : x ∈ ⨆ μ, f.eigenspace μ := hf ▸ Submodule.mem_top
  rw [iSup_split_single _ (0 : K)] at h1
  obtain ⟨a, ha, b, hb, rfl⟩ := Submodule.mem_sup.1 h1
  have ha' : f a = 0 := by simpa using End.mem_eigenspace_iff.1 ha
  have h2 : b ∈ f.maxGenEigenspace 0 := by
    have h3 : a + b ∈ f.maxGenEigenspace 0 :=
      (End.mem_maxGenEigenspace f 0 _).2 ⟨n, by simpa using hx⟩
    simpa using sub_mem h3 (hle 0 ha)
  have h3 : b ∈ ⨆ μ ≠ (0 : K), f.maxGenEigenspace μ := iSup₂_mono (fun μ _ => hle μ) hb
  have h4 : b = 0 := Submodule.disjoint_def.1 (f.independent_maxGenEigenspace 0) b h2 h3
  rw [h4, add_zero, ha']

/-- The weight spaces of a Lie algebra. -/
theorem mem_weightSpace_ofLieAlgebra {H : LieSubalgebra K L} {α : Dual K H} {x : L} :
    x ∈ weightSpace (ofLieAlgebra K L) H.toSubmodule α ↔ ∀ h : H, ⁅(h : L), x⁆ = α h • x := by
  simp only [weightSpace, Submodule.mem_iInf, End.mem_eigenspace_iff]
  rfl

/-- **Link.** The even roots of a Lie algebra, viewed as a Lie superalgebra, are its roots. -/
theorem mem_roots_ofLieAlgebra {H : LieSubalgebra K L} {α : Dual K H} :
    α ∈ roots (ofLieAlgebra K L) H.toSubmodule 0 ↔ H.IsRootOf ⊤ α := by
  refine and_congr_right fun _ => (Submodule.ne_bot_iff _).trans (exists_congr fun x => ?_)
  rw [Submodule.mem_inf, mem_weightSpace_ofLieAlgebra]
  constructor
  · exact fun h => ⟨trivial, h.2, h.1.1⟩
  · exact fun h => ⟨⟨h.2.2, trivial⟩, h.2.1⟩

/-- **Link.** For a subalgebra of a Lie algebra the form on the dual is that of the Lie algebra. -/
theorem rootForm_toSubmodule (H : LieSubalgebra K L) (B : LinearMap.BilinForm K L) :
    rootForm H.toSubmodule B = H.dualForm B :=
  rfl

/-- **Link.** For a subalgebra of a Lie algebra that acts diagonalisably, the split Cartan
subalgebras are the Cartan subalgebras. -/
theorem isSplitCartan_ofLieAlgebra {H : LieSubalgebra K L}
    (h : ⨆ α, weightSpace (ofLieAlgebra K L) H.toSubmodule α = ⊤) :
    IsSplitCartan (ofLieAlgebra K L) H.toSubmodule ↔ H.IsCartanSubalgebra := by
  have hd : ∀ x : H, ⨆ μ, (LieAlgebra.ad K L x).eigenspace μ = ⊤ := fun x =>
    eq_top_iff.2 (h ▸ iSup_le fun α =>
      (iInf_le _ x).trans (le_iSup (LieAlgebra.ad K L x).eigenspace (α x)))
  have h0 : ∀ x, x ∈ weightSpace (ofLieAlgebra K L) H.toSubmodule 0 ⊓ (ofLieAlgebra K L).part 0 ↔
      ∀ y : H, ⁅(y : L), x⁆ = 0 := fun x => by
    rw [Submodule.mem_inf, mem_weightSpace_ofLieAlgebra]
    simp [ofLieAlgebra]
  rw [IsSplitCartan, and_iff_left h]
  constructor
  · intro hH
    have hab : ∀ x y : H, ⁅(x : L), (y : L)⁆ = 0 := fun x y => (h0 y).1 (hH.ge y.2) x
    have : IsLieAbelian H := ⟨fun x y => Subtype.ext (hab x y)⟩
    refine ⟨inferInstance, le_antisymm (fun x hx => ?_) H.le_normalizer⟩
    rw [LieSubalgebra.mem_normalizer_iff'] at hx
    have h1 : x ∈ H.toSubmodule := by
      rw [← hH, h0]
      exact fun y => apply_eq_zero_of_pow (hd y) (n := 2) (hab y ⟨_, hx y y.2⟩)
    exact h1
  · intro hH
    refine Submodule.ext fun x => ?_
    rw [h0]
    constructor
    · intro hx
      have h1 : x ∈ H.normalizer := (H.mem_normalizer_iff' x).2 fun y hy => by
        rw [hx ⟨y, hy⟩]
        exact H.zero_mem
      rw [hH.self_normalizing] at h1
      exact h1
    · intro hx y
      have := hH.nilpotent
      obtain ⟨n, hn⟩ := LieModule.isNilpotent_toEnd_of_isNilpotent K H H y
      refine apply_eq_zero_of_pow (hd y) (n := n) ?_
      have h1 : ∀ (m : ℕ) (z : H),
          ((LieAlgebra.ad K L y ^ m) z : L) = (LieModule.toEnd K H H y ^ m) z := by
        intro m
        induction m with
        | zero => exact fun z => rfl
        | succ m ih =>
          intro z
          rw [pow_succ, pow_succ, Module.End.mul_apply, Module.End.mul_apply, ← ih]
          rfl
      rw [h1 n ⟨x, hx⟩, hn]
      rfl

end LieAlgebra

section Bracket

variable {K L : Type*} [Field K] [AddCommGroup L] [Module K L]

/-- **Property.** The bracket of two weight vectors of a subspace of the even part is a weight
vector for the sum of the weights. -/
theorem bracket_mem_weightSpace {g : LieSuperalgebraB K L} {H : Submodule K L} (hH : H ≤ g.part 0)
    {α β : Dual K H} {i : ZMod 2} {v w : L} (hv : v ∈ weightSpace g H α) (hv' : v ∈ g.part i)
    (hw : w ∈ weightSpace g H β) : g.bracket v w ∈ weightSpace g H (α + β) := by
  refine (Submodule.mem_iInf _).2 fun h => End.mem_eigenspace_iff.2 ?_
  rw [bracket_leibniz g (hH h.2) hv' w, End.mem_eigenspace_iff.1 ((Submodule.mem_iInf _).1 hv h),
    End.mem_eigenspace_iff.1 ((Submodule.mem_iInf _).1 hw h)]
  simp [add_smul]

/-- **Value.** The form on the dual of `H` is the form on `H` under the identification `x ↦ B x`. -/
theorem rootForm_apply {H : Submodule K L} {B : LinearMap.BilinForm K L}
    (hB : Function.Bijective (B.restrict H)) (x y : H) :
    rootForm H B (B.restrict H x) (B.restrict H y) = B x y :=
  dualForm_apply hB x y

/-- **Value.** For a form on `osp(1|2)` with `B(h, h) = 2` the odd root `δ` has square length
`1 / 2` and the even root `2δ` has square length `2`. -/
theorem rootForm_osp {B : LinearMap.BilinForm ℚ (Fin 5 → ℚ)} (hB : B (ospH ℚ) (ospH ℚ) = 2) :
    rootForm (ospCartan ℚ) B (ospWeight 1) (ospWeight 1) = 1 / 2 ∧
      rootForm (ospCartan ℚ) B (ospWeight 2) (ospWeight 2) = 2 := by
  have h (c d : ℚ) := dualForm_ospWeight (B := B.restrict (ospCartan ℚ)) two_ne_zero hB c d
  constructor
  · exact (h 1 1).trans (by norm_num)
  · exact (h 2 2).trans (by norm_num)

end Bracket

end Published2.LieSuper.RootsSanity
