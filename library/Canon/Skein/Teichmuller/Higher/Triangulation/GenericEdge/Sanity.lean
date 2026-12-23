/-
Tests for generic edges.
-/
import Canon.Lemmas.AdditionalLemmas.SpecialGraphs
import Canon.Skein.Teichmuller.Higher.Triangulation.GenericEdge

/-!
# Tests: generic edges

The examples of Fock and Goncharov: in the quadrilateral and in the twofold cover of an eye the
edges are generic, in the eye itself they are not.
-/

namespace AdditionalLemmas.GenericEdgeSanity

noncomputable section

open SpecialGraphs IsGenericEdge Matrix HigherTeichmuller TrivalentRibbonGraph

section Pushforward

variable {G H : Type*} [Group G] [Group H] {Γ : TrivalentRibbonGraph} {P : Subgroup G}
  {Q : Subgroup H} {s : Subgroup.center G} {t : Subgroup.center H}

/-- The map of flags induced by a homomorphism of groups. -/
def flagMap (φ : G →* H) (hP : P ≤ Q.comap φ) : G ⧸ P → H ⧸ Q :=
  Quotient.map' φ fun a b h => by
    rw [QuotientGroup.leftRel_apply] at h ⊢
    simpa using hP h

theorem flagMap_smul (φ : G →* H) (hP : P ≤ Q.comap φ) (g : G) (x : G ⧸ P) :
    flagMap φ hP (g • x) = φ g • flagMap φ hP x := by
  induction x using QuotientGroup.induction_on with
  | H x => exact congrArg (QuotientGroup.mk (s := Q)) (map_mul φ g x)

/-- The local system for `H` obtained from one for `G` along a homomorphism. -/
def pushforward (φ : G →* H) (hP : P ≤ Q.comap φ) (hs : φ s = t)
    (L : Γ.FlaggedLocalSystem G P s) : Γ.FlaggedLocalSystem H Q t where
  conn := ⟨fun h => φ (L.conn.transport h),
    fun h hh => by rw [← map_mul, L.conn.transport_pair h hh, hs],
    fun h hh => by rw [L.conn.transport_leg h hh, map_one]⟩
  flag c := flagMap φ hP (L.flag c)
  flag_flat c hc := by rw [L.flag_flat c hc, flagMap_smul]

theorem quadFlags_pushforward (φ : G →* H) (hP : P ≤ Q.comap φ) (hs : φ s = t)
    (L : Γ.FlaggedLocalSystem G P s) (h : Γ.Vertex × Fin 3) :
    (pushforward φ hP hs L).quadFlags h = flagMap φ hP ∘ L.quadFlags h := by
  funext i
  fin_cases i
  · rfl
  · rfl
  · rfl
  · exact (flagMap_smul φ hP _ _).symm

end Pushforward

variable {K : Type*} [Field K] {m : ℕ}

theorem unipotentUpper_le : unipotentUpper m K ≤
    ((borelUpper m K).map ProjGenLinGroup.mk).comap SpecialLinearGroup.toPGL := by
  rw [unipotentUpper, Subgroup.closure_le]
  rintro g ⟨i, j, hij, c, hg⟩
  refine ⟨SpecialLinearGroup.toGL g, ?_, rfl⟩
  show (g : Matrix (Fin m) (Fin m) K).IsUpperTriangular
  rw [hg]
  exact blockTriangular_transvection hij.le c

theorem toPGL_twist :
    SpecialLinearGroup.toPGL (twist m K : SpecialLinearGroup (Fin m) K) =
      ((1 : Subgroup.center (ProjGenLinGroup (Fin m) K)) : ProjGenLinGroup (Fin m) K) := by
  have h : (twist m K : SpecialLinearGroup (Fin m) K) ∈
      (SpecialLinearGroup.toPGL (n := Fin m) (R := K)).ker := by
    rw [SpecialLinearGroup.toPGL_ker]
    exact (twist m K).2
  exact h

/-- An invertible matrix is the product of one of determinant one and an upper triangular one. -/
theorem exists_eq_mul (g : GeneralLinearGroup (Fin m) K) :
    ∃ (a : SpecialLinearGroup (Fin m) K) (b : GeneralLinearGroup (Fin m) K),
      b ∈ borelUpper m K ∧ g = SpecialLinearGroup.toGL a * b := by
  obtain ⟨d, hd⟩ : ∃ d : Fin m → K, ∏ i, d i = g.det.1 := by
    rcases m with _ | m
    · exact ⟨1, by simp⟩
    · exact ⟨Fin.cons g.det.1 1, by simp [Fin.prod_univ_succ]⟩
  have hb : (diagonal d).det ≠ 0 := by
    rw [det_diagonal, hd]
    exact g.det.ne_zero
  let b := GeneralLinearGroup.mkOfDetNeZero (diagonal d) hb
  have hdet : (g * b⁻¹).det = 1 := by
    rw [map_mul, map_inv, mul_inv_eq_one]
    refine Units.ext ?_
    show _ = (diagonal d).det
    rw [det_diagonal, hd]
  refine ⟨⟨(g * b⁻¹ : GeneralLinearGroup (Fin m) K), congrArg Units.val hdet⟩, b,
    blockTriangular_diagonal d, Units.ext ?_⟩
  show _ = ((g * b⁻¹ : GeneralLinearGroup (Fin m) K) : Matrix (Fin m) (Fin m) K) * b
  rw [← Units.val_mul, inv_mul_cancel_right]

theorem eval_bind₁ {σ τ : Type*} (p : σ → MvPolynomial τ K) (x : τ → K) (f : MvPolynomial σ K) :
    (MvPolynomial.bind₁ p f).eval x = f.eval fun i => (p i).eval x := by
  simpa [MvPolynomial.eval₂_id] using MvPolynomial.eval₂Hom_bind₁ (RingHom.id K) x p f

/-- **The framed restriction** is surjective at the generic point if the decorated one is. -/
theorem isDense_framed {Γ : TrivalentRibbonGraph} {h : Γ.Vertex × Fin 3}
    (hA : IsDense (fun g : SpecialLinearGroup (Fin m) K => (g : Matrix (Fin m) (Fin m) K))
      (fun g => (g : SpecialLinearGroup (Fin m) K ⧸ unipotentUpper m K))
      (Set.range fun L : Γ.FlaggedLocalSystem (SpecialLinearGroup (Fin m) K) (unipotentUpper m K)
        (twist m K) => L.quadFlags h)) :
    IsDense (fun g : GeneralLinearGroup (Fin m) K => (g : Matrix (Fin m) (Fin m) K))
      (fun g => (ProjGenLinGroup.mk g :
        ProjGenLinGroup (Fin m) K ⧸ (borelUpper m K).map ProjGenLinGroup.mk))
      (Set.range fun L : Γ.FlaggedLocalSystem (ProjGenLinGroup (Fin m) K)
        ((borelUpper m K).map ProjGenLinGroup.mk) 1 => L.quadFlags h) := by
  intro f hf g
  choose a b hb hg using fun i => exists_eq_mul (g i)
  -- the polynomial `f (a b)` in the entries of `a`
  let σ : Fin 4 × Fin m × Fin m → MvPolynomial (Fin 4 × Fin m × Fin m) K := fun p =>
    ∑ k, MvPolynomial.X (p.1, p.2.1, k) * MvPolynomial.C ((b p.1 : Matrix (Fin m) (Fin m) K) k p.2.2)
  have hσ (x : Fin 4 → SpecialLinearGroup (Fin m) K) :
      (MvPolynomial.bind₁ σ f).eval
        (fun p => (x p.1 : Matrix (Fin m) (Fin m) K) p.2.1 p.2.2) =
      f.eval fun p => ((SpecialLinearGroup.toGL (x p.1) * b p.1 :
        GeneralLinearGroup (Fin m) K) : Matrix (Fin m) (Fin m) K) p.2.1 p.2.2 := by
    rw [eval_bind₁]
    congr 2
    funext p
    simp [σ, Matrix.mul_apply]
  have key : (MvPolynomial.bind₁ σ f).eval
      (fun p => (a p.1 : Matrix (Fin m) (Fin m) K) p.2.1 p.2.2) = 0 := by
    refine hA (MvPolynomial.bind₁ σ f) ?_ a
    rintro x ⟨L, hL⟩
    rw [hσ]
    refine hf (fun i => SpecialLinearGroup.toGL (x i) * b i)
      ⟨pushforward SpecialLinearGroup.toPGL unipotentUpper_le toPGL_twist L, ?_⟩
    refine (quadFlags_pushforward _ _ _ L h).trans (funext fun i => ?_)
    refine (congrArg (flagMap SpecialLinearGroup.toPGL unipotentUpper_le) (congrFun hL i)).trans
      (QuotientGroup.eq.2 ⟨b i, hb i, ?_⟩)
    show _ = _ * ProjGenLinGroup.mk (SpecialLinearGroup.toGL (x i) * b i)
    rw [map_mul]
    exact (inv_mul_cancel_left _ _).symm
  rw [hσ] at key
  simpa only [hg] using key

/-- An edge is generic if all quadruples of affine flags occur. -/
theorem isGenericEdge_of_forall {Γ : TrivalentRibbonGraph} {h : Γ.Vertex × Fin 3}
    (hh : (Γ.pair h).1 ≠ h.1)
    (H : ∀ F : Fin 4 → SpecialLinearGroup (Fin m) K ⧸ unipotentUpper m K,
      ∃ L : Γ.FlaggedLocalSystem _ (unipotentUpper m K) (twist m K), L.quadFlags h = F) :
    IsGenericEdge Γ m K h :=
  have hA := fun _ hf g => hf g (H _)
  ⟨hh, hA, isDense_framed hA⟩

section Examples

variable {G : Type*} [Group G] (P : Subgroup G) (s : Subgroup.center G)

/-- The quadrilateral: two triangles with a common side. -/
abbrev square : TrivalentRibbonGraph where
  Vertex := Fin 2
  pair p := ![![(1, 0), (0, 1), (0, 2)], ![(0, 0), (1, 1), (1, 2)]] p.1 p.2
  pair_involutive := by unfold Function.Involutive; decide

/-- The local system on the quadrilateral with four given flags. -/
def squareSystem (F : Fin 4 → G ⧸ P) : square.FlaggedLocalSystem G P s where
  conn := ⟨fun p => ![![1, 1, 1], ![(s : G), 1, 1]] p.1 p.2,
    fun ⟨v, i⟩ hp => by
      fin_cases v <;> fin_cases i <;> first | exact absurd rfl hp | simp,
    fun ⟨v, i⟩ hp => by
      fin_cases v <;> fin_cases i <;> first | rfl | exact absurd hp (by decide)⟩
  flag c := ![![F 0, F 1, F 2], ![F 2, (s : G)⁻¹ • F 3, (s : G)⁻¹ • F 0]] c.1 c.2
  flag_flat := fun ⟨v, i⟩ hp => by
    fin_cases v <;> fin_cases i <;> first | exact absurd rfl hp | simp [faceSucc]

theorem quadFlags_squareSystem (F : Fin 4 → G ⧸ P) :
    (squareSystem P s F).quadFlags ((0 : Fin 2), 0) = F := by
  funext i
  fin_cases i <;> simp [squareSystem, FlaggedLocalSystem.quadFlags]

/-- The left picture of Figure 10.8: the once-punctured square, cut by four spokes.  The triangle
`k` has the corners `ṽ`, `pₖ`, `pₖ₊₁` and the sides `ṽ pₖ`, `pₖ pₖ₊₁`, `pₖ₊₁ ṽ`. -/
abbrev puncturedSquare : TrivalentRibbonGraph where
  Vertex := Fin 4
  pair p := ![(p.1 - 1, 2), (p.1, 1), (p.1 + 1, 0)] p.2
  pair_involutive := by unfold Function.Involutive; decide

/-- The local system on the once-punctured square with trivial monodromy and five given flags. -/
def puncturedSquareSystem (V : G ⧸ P) (F : Fin 4 → G ⧸ P) :
    puncturedSquare.FlaggedLocalSystem G P s where
  conn := ⟨fun p => ![1, 1, (s : G)] p.2,
    fun ⟨v, i⟩ hp => by fin_cases i <;> first | exact absurd rfl hp | simp,
    fun ⟨v, i⟩ hp => by
      fin_cases i
      · exact absurd (show (2 : Fin 3) = 0 from congrArg Prod.snd hp) (by decide)
      · rfl
      · exact absurd (show (0 : Fin 3) = 2 from congrArg Prod.snd hp) (by decide)⟩
  flag c := ![F c.1, (s : G)⁻¹ • F (c.1 + 1), V] c.2
  flag_flat := fun ⟨v, i⟩ hp => by
    fin_cases i <;> first | exact absurd rfl hp | simp [faceSucc]

/-- The middle picture of Figure 10.8: the spoke at `p₁` has been replaced by the diagonal `p₀ p₂`.
The triangles are `ṽ p₀ p₂`, `ṽ p₂ p₃`, `ṽ p₃ p₀` and `p₂ p₀ p₁`. -/
abbrev flippedSquare : TrivalentRibbonGraph where
  Vertex := Fin 4
  pair p := ![![(2, 2), (3, 0), (1, 0)], ![(0, 2), (1, 1), (2, 0)], ![(1, 2), (2, 1), (0, 0)],
    ![(0, 1), (3, 1), (3, 2)]] p.1 p.2
  pair_involutive := by unfold Function.Involutive; decide

/-- The local system on the flipped square with trivial monodromy and five given flags. -/
def flippedSquareSystem (V : G ⧸ P) (F : Fin 4 → G ⧸ P) :
    flippedSquare.FlaggedLocalSystem G P s where
  conn := ⟨fun p => ![![1, 1, (s : G)], ![1, 1, (s : G)], ![1, 1, (s : G)], ![(s : G), 1, 1]] p.1 p.2,
    fun ⟨v, i⟩ hp => by
      fin_cases v <;> fin_cases i <;> first | exact absurd rfl hp | simp,
    fun ⟨v, i⟩ hp => by
      fin_cases v <;> fin_cases i <;> first | rfl | exact absurd hp (by decide)⟩
  flag c := ![![F 0, (s : G)⁻¹ • F 2, V], ![F 2, (s : G)⁻¹ • F 3, V], ![F 3, (s : G)⁻¹ • F 0, V],
    ![F 0, F 1, (s : G)⁻¹ • (s : G)⁻¹ • F 2]] c.1 c.2
  flag_flat := fun ⟨v, i⟩ hp => by
    fin_cases v <;> fin_cases i <;> first | exact absurd rfl hp | simp [faceSucc]

end Examples

/-- **The diagonal of a quadrilateral** is generic. -/
theorem square_isGenericEdge : IsGenericEdge square m K ((0 : Fin 2), 0) :=
  isGenericEdge_of_forall (by decide) fun F => ⟨squareSystem _ _ F, quadFlags_squareSystem _ _ F⟩

/-- **The spokes of the once-punctured square** are generic: Fock and Goncharov's edge `E₁`. -/
theorem puncturedSquare_isGenericEdge (k : Fin 4) : IsGenericEdge puncturedSquare m K (k, 2) := by
  refine isGenericEdge_of_forall (by simp) fun F => ?_
  let s : SpecialLinearGroup (Fin m) K := twist m K
  refine ⟨puncturedSquareSystem _ _ (F 0) fun i =>
    if i = k then F 1 else if i = k + 1 then s • F 2 else s • F 3, ?_⟩
  have h1 : k + 1 ≠ k := by simp
  have h2 : k + 1 + 1 ≠ k := by revert k; decide
  funext i
  fin_cases i <;> simp [puncturedSquareSystem, FlaggedLocalSystem.quadFlags, h1, h2, s]

/-- After the flip at `E₁` the opposite spoke, Fock and Goncharov's edge `E₂`, is still generic. -/
theorem flippedSquare_isGenericEdge : IsGenericEdge flippedSquare m K ((1 : Fin 4), 2) := by
  refine isGenericEdge_of_forall (by decide) fun F => ?_
  let s : SpecialLinearGroup (Fin m) K := twist m K
  refine ⟨flippedSquareSystem _ _ (F 0) ![s • F 3, F 0, F 1, s • F 2], ?_⟩
  funext i
  fin_cases i <;> simp [flippedSquareSystem, FlaggedLocalSystem.quadFlags, s]

theorem unipotentUpper_mulVec {u : SpecialLinearGroup (Fin 2) K} (hu : u ∈ unipotentUpper 2 K) :
    (u : Matrix (Fin 2) (Fin 2) K) *ᵥ ![1, 0] = ![1, 0] := by
  induction hu using Subgroup.closure_induction with
  | mem g hg =>
    obtain ⟨i, j, hij, c, hg⟩ := hg
    obtain ⟨rfl, rfl⟩ : i = 0 ∧ j = 1 := by omega
    rw [hg]
    funext i
    fin_cases i <;> simp [transvection, Matrix.single, mulVec, dotProduct, Fin.sum_univ_two]
  | one => exact one_mulVec _
  | mul x y _ _ hx hy => rw [SpecialLinearGroup.coe_mul, ← mulVec_mulVec, hy, hx]
  | inv x _ hx =>
    conv_lhs => rw [← hx]
    rw [mulVec_mulVec, ← SpecialLinearGroup.coe_mul, inv_mul_cancel, SpecialLinearGroup.coe_one,
      one_mulVec]

/-- The first vector of a frame of an affine flag. -/
def firstVector : SpecialLinearGroup (Fin 2) K ⧸ unipotentUpper 2 K → Fin 2 → K :=
  Quotient.lift (fun g => (g : Matrix (Fin 2) (Fin 2) K) *ᵥ ![1, 0]) fun a b h => by
    have h := unipotentUpper_mulVec (QuotientGroup.leftRel_apply.1 h)
    show (a : Matrix (Fin 2) (Fin 2) K) *ᵥ ![1, 0] = (b : Matrix (Fin 2) (Fin 2) K) *ᵥ ![1, 0]
    conv_lhs => rw [← h]
    rw [mulVec_mulVec, ← SpecialLinearGroup.coe_mul, mul_inv_cancel_left]

theorem firstVector_smul (g : SpecialLinearGroup (Fin 2) K)
    (x : SpecialLinearGroup (Fin 2) K ⧸ unipotentUpper 2 K) :
    firstVector (g • x) = (g : Matrix (Fin 2) (Fin 2) K) *ᵥ firstVector x := by
  induction x using QuotientGroup.induction_on with
  | H x => exact (mulVec_mulVec _ _ _).symm

theorem area_mulVec (g : SpecialLinearGroup (Fin 2) K) (v w : Fin 2 → K) :
    area ((g : Matrix (Fin 2) (Fin 2) K) *ᵥ v) ((g : Matrix (Fin 2) (Fin 2) K) *ᵥ w) = area v w := by
  have h := g.det_coe
  rw [det_fin_two] at h
  simp only [area, mulVec, dotProduct, Fin.sum_univ_two]
  linear_combination (v 0 * w 1 - v 1 * w 0) * h

/-- In the eye two sides of the quadrilateral are glued: the areas along them agree up to sign. -/
theorem area_quadFlags_eye
    (L : eye.FlaggedLocalSystem (SpecialLinearGroup (Fin 2) K) (unipotentUpper 2 K) (twist 2 K)) :
    area (firstVector (L.quadFlags ((0 : Fin 2), 0) 0)) (firstVector (L.quadFlags ((0 : Fin 2), 0) 1)) +
      area (firstVector (L.quadFlags ((0 : Fin 2), 0) 0))
        (firstVector (L.quadFlags ((0 : Fin 2), 0) 3)) = 0 := by
  have h1 : L.flag ((0 : Fin 2), 0) = L.conn.transport ((1 : Fin 2), 1) • L.flag ((1 : Fin 2), 0) :=
    L.flag_flat ((1 : Fin 2), 0) (by decide)
  have h2 : L.flag ((1 : Fin 2), 0) = L.conn.transport ((0 : Fin 2), 1) • L.flag ((0 : Fin 2), 0) :=
    L.flag_flat ((0 : Fin 2), 0) (by decide)
  have h3 : L.flag ((0 : Fin 2), 1) = L.conn.transport ((1 : Fin 2), 0) • L.flag ((1 : Fin 2), 2) :=
    L.flag_flat ((1 : Fin 2), 2) (by decide)
  have h4 : L.conn.transport ((0 : Fin 2), 1) * L.conn.transport ((1 : Fin 2), 0) = twist 2 K :=
    L.conn.transport_pair ((1 : Fin 2), 0) (by decide)
  have h5 : area (firstVector (L.flag ((0 : Fin 2), 0))) (firstVector (L.flag ((0 : Fin 2), 1))) =
      -area (firstVector (L.flag ((1 : Fin 2), 0))) (firstVector (L.flag ((1 : Fin 2), 2))) := by
    rw [← area_mulVec (L.conn.transport ((0 : Fin 2), 1)), ← firstVector_smul, ← firstVector_smul,
      ← h2, h3, ← mul_smul, h4, firstVector_smul]
    simp [twist, area, neg_mulVec, neg_add_eq_sub]
  have h6 : area (firstVector (L.flag ((0 : Fin 2), 0)))
      (firstVector (L.conn.transport ((1 : Fin 2), 1) • L.flag ((1 : Fin 2), 2))) =
      area (firstVector (L.flag ((1 : Fin 2), 0))) (firstVector (L.flag ((1 : Fin 2), 2))) := by
    rw [h1, firstVector_smul, firstVector_smul, area_mulVec]
  exact (congrArg₂ (· + ·) h5 h6).trans (neg_add_cancel _)

/-- **An edge of the eye** is not generic for `m = 2`: the areas along the glued sides agree. -/
theorem eye_not_isGenericEdge : ¬IsGenericEdge eye 2 K ((0 : Fin 2), 0) := by
  rintro ⟨-, hA, -⟩
  open MvPolynomial in
  have h := hA (X (0, 0, 0) * X (1, 1, 0) - X (0, 1, 0) * X (1, 0, 0) +
    (X (0, 0, 0) * X (3, 1, 0) - X (0, 1, 0) * X (3, 0, 0))) ?_
    ![1, SpecialLinearGroup.transvection (zero_ne_one : (0 : Fin 2) ≠ 1).symm 1, 1, 1]
  · simp [SpecialLinearGroup.transvection_coe, Matrix.single] at h
  · rintro g ⟨L, hL⟩
    have h := area_quadFlags_eye L
    simp only [show L.quadFlags ((0 : Fin 2), 0) = _ from hL] at h
    simpa [firstVector, area, mulVec, dotProduct] using h

/-- **The framed flags at an edge of the eye** are generic for `m = 2`, although two corners of the
quadrilateral are glued: the flags there differ by the monodromy. -/
theorem eye_isDense_framed [Infinite K] :
    IsDense (fun g : GeneralLinearGroup (Fin 2) K => (g : Matrix (Fin 2) (Fin 2) K))
      (fun g => (ProjGenLinGroup.mk g :
        ProjGenLinGroup (Fin 2) K ⧸ (borelUpper 2 K).map ProjGenLinGroup.mk))
      (Set.range fun L : eye.FlaggedLocalSystem (ProjGenLinGroup (Fin 2) K)
        ((borelUpper 2 K).map ProjGenLinGroup.mk) 1 => L.quadFlags ((0 : Fin 2), 0)) :=
  fun _ hf => SpecialGraphs.eval_eq_zero fun g L hL => hf g ⟨L, hL⟩

/-- The four flags seen from the other half-edge of an inner edge. -/
theorem quadFlags_pair {G : Type*} [Group G] {Γ : TrivalentRibbonGraph} {P : Subgroup G}
    {s : Subgroup.center G} (L : Γ.FlaggedLocalSystem G P s) {h : Γ.Vertex × Fin 3}
    (hh : Γ.pair h ≠ h) :
    L.quadFlags (Γ.pair h) = fun i => L.conn.transport h • ![L.quadFlags h 2,
      (s : G)⁻¹ • L.quadFlags h 3, (s : G)⁻¹ • L.quadFlags h 0, L.quadFlags h 1] i := by
  have hs := L.conn.transport_pair h hh
  have hA : L.conn.transport h * (s : G)⁻¹ * L.conn.transport (Γ.pair h) = 1 := by
    rw [← hs]
    group
  have h1 := L.flag_flat (h.1, h.2 - 1) (by simpa using hh)
  have h2 := L.flag_flat ((Γ.pair h).1, (Γ.pair h).2 - 1)
    (by simpa [Γ.pair_involutive h] using hh.symm)
  simp only [faceSucc, sub_add_cancel, Prod.mk.eta, Γ.pair_involutive h] at h1 h2
  funext i
  fin_cases i
  · exact h1
  · show L.flag ((Γ.pair h).1, (Γ.pair h).2 + 1) = L.conn.transport h • (s : G)⁻¹ •
      L.conn.transport (Γ.pair h) • L.flag ((Γ.pair h).1, (Γ.pair h).2 + 1)
    rw [smul_smul, smul_smul, hA, one_smul]
  · show L.flag ((Γ.pair h).1, (Γ.pair h).2 - 1) = L.conn.transport h • (s : G)⁻¹ • L.flag h
    rw [h2, smul_smul, smul_smul, hA, one_smul]
  · show L.conn.transport (Γ.pair (Γ.pair h)) •
      L.flag ((Γ.pair (Γ.pair h)).1, (Γ.pair (Γ.pair h)).2 + 1) = _
    rw [Γ.pair_involutive h]
    rfl

/-- A set of quadruples of flags is dense if it contains a dense one up to a rotation, with two of
the flags multiplied by a scalar. -/
theorem isDense_rotate {M F : Type*} {entries : M → Matrix (Fin m) (Fin m) K} {flag : M → F}
    {S S' : Set (Fin 4 → F)} {c : M → M} (hc : Function.Surjective c) {r : K}
    (hr : ∀ x, entries (c x) = r • entries x)
    (hS : ∀ g : Fin 4 → M, flag ∘ g ∈ S → flag ∘ ![g 2, c (g 3), c (g 0), g 1] ∈ S')
    (h : IsDense entries flag S) : IsDense entries flag S' := by
  intro f hf g
  let σ : Fin 4 × Fin m × Fin m → MvPolynomial (Fin 4 × Fin m × Fin m) K := fun p =>
    MvPolynomial.C (![1, r, r, 1] p.1) * MvPolynomial.X (p.1 + 2, p.2)
  have hσ (x : Fin 4 → M) : (MvPolynomial.bind₁ σ f).eval (fun p => entries (x p.1) p.2.1 p.2.2) =
      f.eval fun p => entries (![x 2, c (x 3), c (x 0), x 1] p.1) p.2.1 p.2.2 := by
    rw [eval_bind₁]
    congr 2
    funext ⟨i, p⟩
    fin_cases i <;> simp [σ, hr]
  obtain ⟨x, hx⟩ := hc (g 1)
  obtain ⟨y, hy⟩ := hc (g 2)
  have := h (MvPolynomial.bind₁ σ f) (fun x hx => (hσ x).trans (hf _ (hS x hx))) ![y, g 3, g 0, x]
  rw [hσ] at this
  convert this using 5 with p
  obtain ⟨i, p⟩ := p
  fin_cases i <;> simp [hx, hy]

theorem quadFlags_smul {G : Type*} [Group G] {Γ : TrivalentRibbonGraph} {P : Subgroup G}
    {s : Subgroup.center G} (φ : Γ.Vertex → G) (L : Γ.FlaggedLocalSystem G P s)
    (h : Γ.Vertex × Fin 3) : (φ • L).quadFlags h = fun i => φ h.1 • L.quadFlags h i := by
  funext i
  fin_cases i
  · rfl
  · rfl
  · rfl
  · show (φ • L.conn).transport (Γ.pair h) •
        (φ (Γ.pair h).1 • L.flag ((Γ.pair h).1, (Γ.pair h).2 + 1)) =
      φ h.1 • (L.conn.transport (Γ.pair h) • L.flag ((Γ.pair h).1, (Γ.pair h).2 + 1))
    rw [Connection.smul_transport, Γ.pair_involutive h, smul_smul, smul_smul, inv_mul_cancel_right]

/-- The flags at `h`, rotated, are flags at the other half-edge of the same edge. -/
theorem rotate_mem_range {G : Type*} [Group G] {Γ : TrivalentRibbonGraph} {P : Subgroup G}
    {s : Subgroup.center G} {h : Γ.Vertex × Fin 3} (hh : Γ.pair h ≠ h) {F : Fin 4 → G ⧸ P}
    (hF : F ∈ Set.range fun L : Γ.FlaggedLocalSystem G P s => L.quadFlags h) :
    ![F 2, (s : G)⁻¹ • F 3, (s : G)⁻¹ • F 0, F 1] ∈
      Set.range fun L : Γ.FlaggedLocalSystem G P s => L.quadFlags (Γ.pair h) := by
  obtain ⟨L, rfl⟩ := hF
  refine ⟨(fun _ => (L.conn.transport h)⁻¹ : Γ.Vertex → G) • L, ?_⟩
  have hφ := quadFlags_smul (fun _ => (L.conn.transport h)⁻¹) L (Γ.pair h)
  rw [quadFlags_pair L hh] at hφ
  exact hφ.trans (funext fun i => inv_smul_smul _ _)

/-- **The two half-edges** of an edge are generic together. -/
theorem isGenericEdge_pair {Γ : TrivalentRibbonGraph} {h : Γ.Vertex × Fin 3} :
    IsGenericEdge Γ m K (Γ.pair h) ↔ IsGenericEdge Γ m K h := by
  have key {h : Γ.Vertex × Fin 3} (H : IsGenericEdge Γ m K h) : IsGenericEdge Γ m K (Γ.pair h) := by
    obtain ⟨hh, hA, -⟩ := H
    have hne : Γ.pair h ≠ h := fun h' => hh (congrArg Prod.fst h')
    have hs : (twist m K : SpecialLinearGroup (Fin m) K)⁻¹ = twist m K :=
      inv_eq_of_mul_eq_one_left (Subtype.ext (by
        show (-1 : Matrix (Fin m) (Fin m) K) ^ (m - 1) * (-1) ^ (m - 1) = 1
        rw [← pow_add, ← two_mul, pow_mul, neg_one_sq, one_pow]))
    have hA' : IsDense (fun g : SpecialLinearGroup (Fin m) K => (g : Matrix (Fin m) (Fin m) K))
        (fun g => (g : SpecialLinearGroup (Fin m) K ⧸ unipotentUpper m K))
        (Set.range fun L : Γ.FlaggedLocalSystem (SpecialLinearGroup (Fin m) K) (unipotentUpper m K)
          (twist m K) => L.quadFlags (Γ.pair h)) := by
      refine isDense_rotate (c := fun x => (twist m K : SpecialLinearGroup (Fin m) K)⁻¹ * x)
        (Group.mulLeft_bijective _).2 (r := (-1) ^ (m - 1)) (fun x => ?_) (fun g hg => ?_) hA
      · rw [hs]
        show (-1 : Matrix (Fin m) (Fin m) K) ^ (m - 1) * x = (-1 : K) ^ (m - 1) • x.1
        rcases Nat.even_or_odd (m - 1) with h | h
        · rw [h.neg_one_pow, h.neg_one_pow, one_mul, one_smul]
        · rw [h.neg_one_pow, h.neg_one_pow, neg_one_mul, neg_one_smul]
      · convert rotate_mem_range hne hg using 1
        funext i
        fin_cases i <;> rfl
    exact ⟨by rw [Γ.pair_involutive h]; exact hh.symm, hA', isDense_framed hA'⟩
  exact ⟨fun H => Γ.pair_involutive h ▸ key H, key⟩

/-- A generic edge does not lie on the boundary. -/
theorem isInteriorEdge_edgeOf {Γ : TrivalentRibbonGraph} {h : Γ.Vertex × Fin 3}
    (hg : IsGenericEdge Γ m K h) : Γ.dualTriangulation.IsInteriorEdge (Γ.edgeOf h) := by
  have hne : h ≠ Γ.pair h := fun he => hg.1 (congrArg Prod.fst he.symm)
  have key (q : Γ.Vertex × Fin 3) :
      Γ.edgeOf q = Γ.edgeOf h ↔ q ∈ ({h, Γ.pair h} : Finset (Γ.Vertex × Fin 3)) := by
    rw [Finset.mem_insert, Finset.mem_singleton]
    refine ⟨fun hq => ?_, ?_⟩
    · have hm : q ∈ (Γ.edgeOf q).1 := Finset.mem_insert_self _ _
      rw [hq] at hm
      simpa [edgeOf] using hm
    · rintro (rfl | rfl)
      · rfl
      · exact Subtype.ext (by simp only [edgeOf, Γ.pair_involutive h, Finset.pair_comm])
  exact (Nat.card_congr (Equiv.subtypeEquivRight key)).trans
    ((Nat.card_eq_finsetCard _).trans (Finset.card_pair hne))

/-- The inner edge of a self-folded triangle and an edge on the boundary are the diagonal of no
quadrilateral, and so they are not generic. -/
theorem foldedTriangle_not_isGenericEdge (i : Fin 3) : ¬IsGenericEdge foldedTriangle m K ((), i) :=
  fun h => h.1 rfl

/-- The element `s_G` is `-1` for `SL_2` and `1` for `SL_3`. -/
theorem twist_two_three : (twist 2 K : SpecialLinearGroup (Fin 2) K) = -1 ∧
    (twist 3 K : SpecialLinearGroup (Fin 3) K) = 1 :=
  ⟨Subtype.ext (pow_one _), Subtype.ext neg_one_sq⟩

end

end AdditionalLemmas.GenericEdgeSanity
