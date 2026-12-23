import Canon.Skein.Teichmuller.Higher.Coordinates
import Mathlib.Algebra.Field.ZMod

noncomputable section
namespace WideningProbe.VertexTwist
open HigherTeichmuller TrivalentRibbonGraph Matrix

/-- `7` is prime (for the field structure on `ZMod 7`). -/
instance fact_prime_seven : Fact (Nat.Prime 7) := ⟨Nat.prime_seven⟩

/-- Every element of `U⁺ ⊂ SL_{n+1}(K)` fixes the first basis vector `e₁`. -/
theorem unipotentUpper_fixes_first {K : Type*} [Field K] {n : ℕ}
    (u : SpecialLinearGroup (Fin (n + 1)) K) (hu : u ∈ unipotentUpper (n + 1) K) :
    (u : Matrix (Fin (n + 1)) (Fin (n + 1)) K) *ᵥ Pi.single 0 1 = Pi.single 0 1 := by
  induction hu using Subgroup.closure_induction with
  | mem g hg =>
    obtain ⟨i, j, hij, c, hg⟩ := hg
    have hj : j ≠ 0 := by rintro rfl; simp at hij
    rw [hg, mulVec_single, MulOpposite.op_one, one_smul]
    ext r
    simp [transvection, Matrix.single, Matrix.one_apply, Pi.single_apply, hj]
  | one => rw [SpecialLinearGroup.coe_one, one_mulVec]
  | mul g h _ _ hg hh => rw [SpecialLinearGroup.coe_mul, ← mulVec_mulVec, hh, hg]
  | inv g _ hg =>
    conv_lhs => rw [← hg]
    rw [mulVec_mulVec, ← SpecialLinearGroup.coe_mul, inv_mul_cancel, SpecialLinearGroup.coe_one,
      one_mulVec]

/-- The first column of the chosen representative of the affine flag `g U⁺` is `g e₁`. -/
theorem firstColumn_out_mk {K : Type*} [Field K] {n : ℕ}
    (g : SpecialLinearGroup (Fin (n + 1)) K) :
    (((QuotientGroup.mk g : SpecialLinearGroup (Fin (n + 1)) K ⧸ unipotentUpper (n + 1) K).out :
      SpecialLinearGroup (Fin (n + 1)) K) : Matrix (Fin (n + 1)) (Fin (n + 1)) K)ᵀ 0 =
      (g : Matrix (Fin (n + 1)) (Fin (n + 1)) K) *ᵥ Pi.single 0 1 := by
  obtain ⟨u, hu⟩ := QuotientGroup.mk_out_eq_mul (unipotentUpper (n + 1) K) g
  have h1 := unipotentUpper_fixes_first (u : SpecialLinearGroup (Fin (n + 1)) K) u.2
  rw [hu]
  calc ((g * u : SpecialLinearGroup (Fin (n + 1)) K) : Matrix (Fin (n + 1)) (Fin (n + 1)) K)ᵀ 0
      = ((g * u : SpecialLinearGroup (Fin (n + 1)) K) : Matrix (Fin (n + 1)) (Fin (n + 1)) K) *ᵥ
          Pi.single 0 1 := by rw [mulVec_single, MulOpposite.op_one, one_smul]; rfl
    _ = _ := by rw [SpecialLinearGroup.coe_mul, ← mulVec_mulVec, h1]

/-- `Δ_{1,1,1}(X, Y, Z) = Δ_ω(x₁, y₁, z₁)` on frames of `K³`. -/
theorem wedgeMinor_one_one_one {K : Type*} [Field K] (x : Fin 3 → Fin 3 → Fin 3 → K) :
    wedgeMinor x ![1, 1, 1] = (Matrix.of ![x 0 0, x 1 0, x 2 0]).det := by
  have hs : ∑ i, (![1, 1, 1] : Fin 3 → ℕ) i = 3 := by simp [Fin.sum_univ_succ]
  rw [wedgeMinor, dif_pos hs]
  congr 1; ext j c; fin_cases j <;> rfl

/-- For every two-gon monodromy `s` (the source's `s = s_G` among them: this gives the printed
`Δ^v_{1,1,1}(X, Y, Z) = Δ_ω(x₁, y₁, z₁)` back) and every representative `L` of a gauge class, the
vertex function of the class at `v` and `(1, 1, 1)` is `Δ_ω(g₀ e₁, g₁ e₁, g₂ e₁)` for any frames
`gᵢ` of the flags at the corners `(v, i - 1)`. -/
theorem vertexFunction_one_one_one_of_rep {K : Type*} [Field K] {Γ : TrivalentRibbonGraph}
    {s : Subgroup.center (SpecialLinearGroup (Fin 3) K)}
    (L : FlaggedLocalSystem (SpecialLinearGroup (Fin 3) K) Γ (unipotentUpper 3 K) s)
    (v : Γ.Vertex) (g : Fin 3 → SpecialLinearGroup (Fin 3) K)
    (hg : ∀ i, L.flag (v, i - 1) = QuotientGroup.mk (g i)) :
    vertexFunction (Quotient.mk _ L :
      Γ.DecoratedModuli (SpecialLinearGroup (Fin 3) K) (unipotentUpper 3 K) s) v ![1, 1, 1] =
      (Matrix.of fun i => (g i : Matrix (Fin 3) (Fin 3) K) *ᵥ Pi.single 0 1).det := by
  have det_of_mulVec : ∀ (A : Matrix (Fin 3) (Fin 3) K) (w : Fin 3 → Fin 3 → K),
      (Matrix.of fun i => A *ᵥ w i).det = A.det * (Matrix.of w).det := by
    intro A w
    have h : (Matrix.of fun i => A *ᵥ w i) = Matrix.of w * Aᵀ := by
      ext i j
      simp only [Matrix.of_apply, Matrix.mulVec, dotProduct, Matrix.mul_apply,
        Matrix.transpose_apply]
      exact Finset.sum_congr rfl fun k _ => mul_comm _ _
    rw [h, det_mul, det_transpose, mul_comm]
  obtain ⟨φ, hφ⟩ := MulAction.mem_orbit_iff.mp (MulAction.orbitRel_apply.mp
    (Quotient.mk_out (s := MulAction.orbitRel (Γ.Vertex → SpecialLinearGroup (Fin 3) K) _) L))
  have hx : ∀ i : Fin 3, ((Quotient.out ((Quotient.out (Quotient.mk _ L :
      Γ.DecoratedModuli (SpecialLinearGroup (Fin 3) K) (unipotentUpper 3 K) s)).flag (v, i - 1)) :
      SpecialLinearGroup (Fin 3) K) : Matrix (Fin 3) (Fin 3) K)ᵀ 0 =
      (φ v : Matrix (Fin 3) (Fin 3) K) *ᵥ ((g i : Matrix (Fin 3) (Fin 3) K) *ᵥ Pi.single 0 1) := by
    intro i
    rw [← hφ]
    show ((Quotient.out (φ v • L.flag (v, i - 1)) : SpecialLinearGroup (Fin 3) K) :
      Matrix (Fin 3) (Fin 3) K)ᵀ 0 = _
    rw [hg i, MulAction.Quotient.smul_mk, smul_eq_mul, firstColumn_out_mk (n := 2),
      SpecialLinearGroup.coe_mul, ← mulVec_mulVec]
  have hd := det_of_mulVec (φ v : Matrix (Fin 3) (Fin 3) K)
    (fun i => (g i : Matrix (Fin 3) (Fin 3) K) *ᵥ Pi.single 0 1)
  rw [SpecialLinearGroup.det_coe, one_mul] at hd
  have h1 : (-1 : K) ^ ((3 - 1) * (![1, 1, 1] 0 * ![1, 1, 1] 2)) = 1 := by simp
  rw [vertexFunction, h1, one_mul]
  refine (wedgeMinor_one_one_one fun i => ((Quotient.out ((Quotient.out (Quotient.mk _ L :
      Γ.DecoratedModuli (SpecialLinearGroup (Fin 3) K) (unipotentUpper 3 K) s)).flag (v, i - 1)) :
      SpecialLinearGroup (Fin 3) K) : Matrix (Fin 3) (Fin 3) K)ᵀ).trans ?_
  rw [hx 0, hx 1, hx 2, ← hd]
  congr 1; ext i j; fin_cases i <;> rfl

/-- The cyclic permutation matrix `e₁ ↦ e₂ ↦ e₃ ↦ e₁` in `SL₃(𝔽₇)`. -/
def cycSL : SpecialLinearGroup (Fin 3) (ZMod 7) :=
  ⟨!![0, 0, 1; 1, 0, 0; 0, 1, 0], by rw [det_fin_three]; decide⟩

/-- The square of `cycSL`, `e₁ ↦ e₃`, in `SL₃(𝔽₇)`. -/
def cycSqSL : SpecialLinearGroup (Fin 3) (ZMod 7) :=
  ⟨!![0, 1, 0; 0, 0, 1; 1, 0, 0], by rw [det_fin_three]; decide⟩

/-- The scalar `2 · 1 ∈ SL₃(𝔽₇)` (`2³ = 8 = 1` in `𝔽₇`). -/
def scalarSL : SpecialLinearGroup (Fin 3) (ZMod 7) :=
  ⟨!![2, 0, 0; 0, 2, 0; 0, 0, 2], by rw [det_fin_three]; decide⟩

/-- `scalarSL` is the scalar matrix `2 • 1`. -/
theorem scalarSL_coe : (scalarSL : Matrix (Fin 3) (Fin 3) (ZMod 7)) = (2 : ZMod 7) • 1 := by
  ext i j; fin_cases i <;> fin_cases j <;> decide

/-- The scalar `2 · 1` as an element of the centre of `SL₃(𝔽₇)`. -/
def scalarCenter : Subgroup.center (SpecialLinearGroup (Fin 3) (ZMod 7)) :=
  ⟨scalarSL, Subgroup.mem_center_iff.mpr fun g => Subtype.ext (by
    rw [SpecialLinearGroup.coe_mul, SpecialLinearGroup.coe_mul, scalarSL_coe, mul_smul_comm,
      smul_mul_assoc, mul_one, one_mul])⟩

/-- The quadrilateral graph (a disc with four marked points): two vertices joined by the inner
edge `(0, 0) ↔ (1, 0)`, the other four half-edges legs. -/
abbrev quadGraph : TrivalentRibbonGraph where
  Vertex := Fin 2
  pair p := if p.2 = 0 then (1 - p.1, p.2) else p
  pair_involutive := by unfold Function.Involutive; decide

/-- A decorated `SL₃(𝔽₇)`-system on the quadrilateral graph with two-gon monodromy `s = 2 · 1`:
the transport along `(0, 0)` is `s`, along `(1, 0)` it is `1` (the two sides of the inner edge
compose to `s`), legs carry `1`. The affine flags at the corners `(0, 2)`, `(0, 0)`, `(0, 1)` are
`U⁺`, `c U⁺`, `c² U⁺` (`c` the cyclic permutation); at `(1, 0)` it is `s U⁺`, carried across the
inner edge from `(0, 2)`, at `(1, 2)` it is `c U⁺`, and at `(1, 1)` it is `U⁺`. -/
def quadSystem :
    FlaggedLocalSystem (SpecialLinearGroup (Fin 3) (ZMod 7)) quadGraph (unipotentUpper 3 (ZMod 7))
      scalarCenter :=
  let T : quadGraph.Vertex × Fin 3 → SpecialLinearGroup (Fin 3) (ZMod 7) := fun h =>
    ![![scalarSL, 1, 1], ![1, 1, 1]] h.1 h.2
  let F : quadGraph.Vertex × Fin 3 → SpecialLinearGroup (Fin 3) (ZMod 7) := fun c =>
    ![![cycSL, cycSqSL, 1], ![scalarSL, 1, cycSL]] c.1 c.2
  have hT : ∀ h, quadGraph.pair h ≠ h → T (quadGraph.pair h) * T h = scalarSL := by
    decide +kernel
  have hL : ∀ h, quadGraph.pair h = h → T h = 1 := by
    decide +kernel
  have hF : ∀ c, quadGraph.pair (c.1, c.2 + 1) ≠ (c.1, c.2 + 1) →
      F (quadGraph.faceSucc c) = T (c.1, c.2 + 1) * F c := by
    decide +kernel
  ⟨⟨T, hT, hL⟩, fun c => QuotientGroup.mk (F c), fun c hc => by
    show (QuotientGroup.mk (F (quadGraph.faceSucc c)) :
      SpecialLinearGroup (Fin 3) (ZMod 7) ⧸ unipotentUpper 3 (ZMod 7)) =
        T (c.1, c.2 + 1) • QuotientGroup.mk (F c)
    rw [MulAction.Quotient.smul_mk, hF c hc]
    rfl⟩

/-- The instance: the vertex function of the class of `quadSystem` (a point of `A_{SL₃,Γ}` over
`𝔽₇` with `s = 2 · 1`) at the vertex `0` and `(1, 1, 1)` is `Δ_ω(e₁, e₂, e₃) = 1`, not the
fallback `0`. -/
theorem quadSystem_vertexFunction :
    vertexFunction (Quotient.mk _ quadSystem :
      quadGraph.DecoratedModuli (SpecialLinearGroup (Fin 3) (ZMod 7))
        (unipotentUpper 3 (ZMod 7)) scalarCenter) (0 : Fin 2) ![1, 1, 1] = 1 := by
  rw [vertexFunction_one_one_one_of_rep quadSystem (0 : Fin 2) ![1, cycSL, cycSqSL]
    (fun i => by fin_cases i <;> rfl)]
  have hM : (Matrix.of fun i => ((![1, cycSL, cycSqSL] : Fin 3 → SpecialLinearGroup (Fin 3)
      (ZMod 7)) i : Matrix (Fin 3) (Fin 3) (ZMod 7)) *ᵥ Pi.single 0 1) = 1 := by
    decide +kernel
  rw [hM, det_one]

/-- The dropped assumption fails at that instance: its two-gon monodromy `s = 2 · 1` is not the
source's `s_G = (-1)^{m-1} = 1` for `m = 3`. -/
theorem quadSystem_twist_ne :
    ((scalarCenter : SpecialLinearGroup (Fin 3) (ZMod 7)) : Matrix (Fin 3) (Fin 3) (ZMod 7)) ≠
      (-1) ^ (3 - 1) := by
  decide +kernel

end WideningProbe.VertexTwist
