import Canon.RepresentationTheory.Modular.AJS.GradedModule
import Mathlib.Algebra.MonoidAlgebra.Grading
import Mathlib.Data.ZMod.Basic

open CategoryTheory WeaklyEquivariantModuleCat

namespace RT.Witnesses.RepresentationTheory.Modular.AJS.GradedModule

section Laurent

/-- The Laurent polynomial ring `ℚ[t, t⁻¹] = ℚ[ℤ]`, the coordinate ring of `G_m`. -/
abbrev Lq : Type := AddMonoidAlgebra ℚ ℤ

/-- The `G_m`-weight spaces of `ℚ[t, t⁻¹]`: `U_n = ℚ tⁿ`. -/
abbrev weightsL : ℤ → Submodule ℚ Lq := AddMonoidAlgebra.grade ℚ

/-- `t ∈ U_1`. -/
noncomputable abbrev tL : Lq := AddMonoidAlgebra.single 1 1

/-- The regular module `U = ℚ[t, t⁻¹]` of the coordinate ring of `C = G_m`, graded by
`C`-weight (`M_n = ℚ tⁿ`): a `G_m`-equivariant finitely generated `U`-module.
Catalogue: rt-def-weakly-equivariant-categories-mod-c-fg. -/
noncomputable def laurentRegular : WeaklyEquivariantModuleCat.{0} weightsL where
  carrier := Lq
  grading := weightsL

/-- The shifted grading `n ↦ U_{n+1}` is a direct sum decomposition. -/
theorem shiftGrading_isInternal : DirectSum.IsInternal fun n : ℤ => weightsL (n + 1) := by
  have h := (AddMonoidAlgebra.grade.isInternal (R := ℚ) (ι := ℤ))
  rw [DirectSum.isInternal_submodule_iff_iSupIndep_and_iSup_eq_top] at h ⊢
  refine ⟨iSupIndep.comp h.1 (add_left_injective 1), ?_⟩
  rw [← h.2]
  exact (add_right_surjective (1 : ℤ)).iSup_comp (fun n => weightsL n)

noncomputable instance : DirectSum.Decomposition fun n : ℤ => weightsL (n + 1) :=
  shiftGrading_isInternal.chooseDecomposition

instance : SetLike.GradedSMul weightsL fun n : ℤ => weightsL (n + 1) where
  smul_mem {i j} a m ha hm := by
    rw [vadd_eq_add, add_assoc]
    exact SetLike.GradedMul.mul_mem ha hm

/-- The shift `U(-1)` of the regular module (`M_n = ℚ t^{n+1}`).
Catalogue: rt-def-weakly-equivariant-categories-mod-c-fg. -/
noncomputable def laurentShift : WeaklyEquivariantModuleCat.{0} weightsL where
  carrier := Lq
  grading := fun n => weightsL (n + 1)

/-- `U_n t ⊆ U_{n+1}`. -/
theorem mul_tL_mem {n : ℤ} {x : Lq} (hx : x ∈ weightsL n) : x * tL ∈ weightsL (n + 1) :=
  SetLike.GradedMul.mul_mem hx (AddMonoidAlgebra.single_mem_grade (R := ℚ) 1 1)

/-- Multiplication by `t`, a `C`-equivariant `U`-linear map `U → U(-1)` (`t U_n ⊆ U_{n+1}`).
Catalogue: rt-def-weakly-equivariant-categories-mod-c-fg. -/
noncomputable def mulT : WeaklyEquivariantModuleCat.Hom laurentRegular laurentShift where
  hom := LinearMap.mulRight Lq tL
  map_grading _ _ hx := mul_tL_mem hx

/-- `mulT` is not the zero morphism: `1 ↦ t`. -/
theorem mulT_hom_ne_zero : mulT.hom ≠ 0 := by
  intro h
  have h1 := LinearMap.congr_fun h (AddMonoidAlgebra.single 0 1 : Lq)
  change (AddMonoidAlgebra.single 0 1 : Lq) * tL = 0 at h1
  rw [AddMonoidAlgebra.single_mul_single, zero_add, one_mul] at h1
  exact one_ne_zero (AddMonoidAlgebra.single_eq_zero.1 h1)

end Laurent

section GLTwo

attribute [local instance 100] LieRing.ofAssociativeRing

/-- `k = F_3`. -/
abbrev F3 : Type := ZMod 3

/-- The natural representation `V = k²`. -/
abbrev V2 : Type := Fin 2 → F3

/-- `g = gl_2 = End(V)`. -/
abbrev gl2 : Type := Module.End F3 V2

/-- The `T`-weight spaces of `V`: `V_{(1,0)} = k e_0`, `V_{(0,1)} = k e_1`, else `0`. -/
def wt (ν : ℤ × ℤ) : Submodule F3 V2 :=
  if ν = (1, 0) then LinearMap.ker (LinearMap.proj 1)
  else if ν = (0, 1) then LinearMap.ker (LinearMap.proj 0) else ⊥

theorem mem_wt_10 (m : V2) : m ∈ wt (1, 0) ↔ m 1 = 0 := by simp [wt]

theorem mem_wt_01 (m : V2) : m ∈ wt (0, 1) ↔ m 0 = 0 := by simp [wt]

theorem mem_wt_other {ν : ℤ × ℤ} (h1 : ν ≠ (1, 0)) (h2 : ν ≠ (0, 1)) (m : V2) :
    m ∈ wt ν ↔ m = 0 := by simp [wt, h1, h2]

/-- The splitting `v = v_0 e_0 + v_1 e_1`. -/
def wtDecompose (v : V2) : DirectSum (ℤ × ℤ) fun ν => wt ν :=
  DirectSum.of (fun ν => wt ν) (1, 0) ⟨Pi.single 0 (v 0), by simp [mem_wt_10]⟩ +
    DirectSum.of (fun ν => wt ν) (0, 1) ⟨Pi.single 1 (v 1), by simp [mem_wt_01]⟩

theorem wtDecompose_add (v w : V2) : wtDecompose (v + w) = wtDecompose v + wtDecompose w := by
  simp only [wtDecompose, Pi.add_apply]
  rw [← add_add_add_comm, ← map_add, ← map_add]
  congr 2 <;> ext1 <;> simp [Pi.single_add]

noncomputable instance wtDecomposition : DirectSum.Decomposition wt where
  decompose' := wtDecompose
  left_inv v := by
    funext i
    fin_cases i <;> simp [wtDecompose]
  right_inv x := by
    have e : ∀ ν (h : (0 : V2) ∈ wt ν), (⟨0, h⟩ : wt ν) = 0 := fun _ _ => rfl
    induction x using DirectSum.induction_on with
    | zero =>
      simp only [map_zero]
      simp only [wtDecompose, Pi.zero_apply, Pi.single_zero, e, map_zero, add_zero]
    | of ν m =>
      obtain ⟨m, hm⟩ := m
      simp only [DirectSum.coeAddMonoidHom_of]
      by_cases h1 : ν = (1, 0)
      · subst h1
        have h1' : m 1 = 0 := (mem_wt_10 m).1 hm
        have e0 : DirectSum.of (fun ν => wt ν) (1, 0)
            ⟨Pi.single 0 (m 0), by simp [mem_wt_10]⟩ = DirectSum.of _ (1, 0) ⟨m, hm⟩ := by
          congr 1; ext1; funext i; fin_cases i <;> simp [h1']
        have e1 : DirectSum.of (fun ν => wt ν) (0, 1)
            ⟨Pi.single 1 (m 1), by simp [mem_wt_01]⟩ = 0 := by
          rw [← map_zero (DirectSum.of (fun ν => wt ν) (0, 1))]; congr 1; ext1; simp [h1']
        exact (congrArg₂ (· + ·) e0 e1).trans (add_zero _)
      by_cases h2 : ν = (0, 1)
      · subst h2
        have h2' : m 0 = 0 := (mem_wt_01 m).1 hm
        have e0 : DirectSum.of (fun ν => wt ν) (1, 0)
            ⟨Pi.single 0 (m 0), by simp [mem_wt_10]⟩ = 0 := by
          rw [← map_zero (DirectSum.of (fun ν => wt ν) (1, 0))]; congr 1; ext1; simp [h2']
        have e1 : DirectSum.of (fun ν => wt ν) (0, 1)
            ⟨Pi.single 1 (m 1), by simp [mem_wt_01]⟩ = DirectSum.of _ (0, 1) ⟨m, hm⟩ := by
          congr 1; ext1; funext i; fin_cases i <;> simp [h2']
        exact (congrArg₂ (· + ·) e0 e1).trans (zero_add _)
      · have hm0 : m = 0 := (mem_wt_other h1 h2 m).1 hm
        subst hm0
        simp only [wtDecompose, Pi.zero_apply, Pi.single_zero, e, map_zero, add_zero]
    | add x y hx hy =>
      rw [map_add, wtDecompose_add, hx, hy]

/-- The root decomposition of `gl_2`: `g_α` = the maps sending `V_ν` into `V_{ν+α}`
(`g_0 = t` the diagonal matrices, `g_{(1,-1)} = k E_{12}`, `g_{(-1,1)} = k E_{21}`, else `0`). -/
abbrev roots2 : ℤ × ℤ → Submodule F3 gl2 := GradedModule.homWeight (A := F3) wt wt

/-- The diagonal entry `h ↦ (h e_i)_i` on `t = g_0`. -/
def diagEntry (i : Fin 2) : roots2 0 →ₗ[F3] F3 where
  toFun h := (h : gl2) (Pi.single i 1) i
  map_add' _ _ := rfl
  map_smul' _ _ := rfl

/-- The differential `d(a, b)(h) = a h_{00} + b h_{11}` of the character
`diag(s, u) ↦ s^a u^b` of `T`. -/
def d2 : ℤ × ℤ →+ Module.Dual F3 (roots2 0) where
  toFun ν := (ν.1 : F3) • diagEntry 0 + (ν.2 : F3) • diagEntry 1
  map_zero' := by simp
  map_add' a b := by
    simp only [Prod.fst_add, Prod.snd_add, Int.cast_add, add_smul]
    abel

theorem d2_apply (ν : ℤ × ℤ) (h : roots2 0) :
    d2 ν h = ν.1 * (h : gl2) (Pi.single 0 1) 0 + ν.2 * (h : gl2) (Pi.single 1 1) 1 := rfl

/-- The natural representation `k²` of `gl_2` over `F_3` is a `(G_1)T`-module for the diagonal
torus `T` of `GL_2` (`X = ℤ²`, `e_0` of weight `(1,0)`, `e_1` of weight `(0,1)`), the root
grading of `gl_2` and the `[p]`-map `x ↦ x³` of `Lie(GL_2)`.
Catalogue: rt-def-t-module-g-t-module. -/
noncomputable def naturalGLTwo :
    LieModule.RestrictedTorusModule F3 gl2 V2 (ℤ × ℤ) (fun x => x ^ 3) roots2 d2 where
  grading := wt
  decomposition := wtDecomposition
  restricted x := by simp [ZMod.ringChar_zmod_n, LieModule.toEnd_module_end]
  root_mem α ν x hx m hm := by
    rw [Module.End.lie_apply, add_comm]
    exact hx ν m hm
  weight ν m hm h := by
    rw [Module.End.lie_apply, d2_apply]
    have hh : ∀ i : Fin 2, ∀ c : F3, (h : gl2) (Pi.single i c) = c • (h : gl2) (Pi.single i 1) :=
      fun i c => by
        rw [← (h : gl2).map_smul, ← Pi.single_smul', smul_eq_mul, mul_one]
    by_cases h1 : ν = (1, 0)
    · subst h1
      have hm1 : m 1 = 0 := (mem_wt_10 m).1 hm
      have he : (h : gl2) (Pi.single 0 1) ∈ wt ((1, 0) + 0) :=
        h.2 (1, 0) _ (by simp [mem_wt_10])
      rw [add_zero, mem_wt_10] at he
      have hs : m = Pi.single 0 (m 0) := by funext i; fin_cases i <;> simp [hm1]
      rw [hs, hh]
      funext i
      fin_cases i <;> simp [he]
      ring
    by_cases h2 : ν = (0, 1)
    · subst h2
      have hm0 : m 0 = 0 := (mem_wt_01 m).1 hm
      have he : (h : gl2) (Pi.single 1 1) ∈ wt ((0, 1) + 0) :=
        h.2 (0, 1) _ (by simp [mem_wt_01])
      rw [add_zero, mem_wt_01] at he
      have hs : m = Pi.single 1 (m 1) := by funext i; fin_cases i <;> simp [hm0]
      rw [hs, hh]
      funext i
      fin_cases i <;> simp [he]
      ring
    · have hm0 : m = 0 := (mem_wt_other h1 h2 m).1 hm
      subst hm0
      simp

end GLTwo

end RT.Witnesses.RepresentationTheory.Modular.AJS.GradedModule
