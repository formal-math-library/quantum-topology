import Canon.Skein.Spider.TemperleyLieb

open Spider Spider.CrossinglessMatching LieAlgebra.SpecialLinear

namespace QT.Witnesses.Skein.Spider.TemperleyLieb

/-- One strand. -/
abbrev s1 : FreeMonoid Unit := FreeMonoid.of ()
/-- Two strands. -/
abbrev s2 : FreeMonoid Unit := s1 * s1

section Spider

variable {R : Type*} [CommRing R]

/-- The join of two basis webs is the basis web of their juxtaposition. -/
theorem join_single (δ : R) (a b : FreeMonoid Unit) (m₁ : CrossinglessMatching a.length)
    (m₂ : CrossinglessMatching b.length) :
    (a1Spider R δ).join a b (Finsupp.single m₁ 1) (Finsupp.single m₂ 1) =
      (Finsupp.single ((m₁.join m₂).cast (FreeMonoid.length_mul a b).symm) 1 :
        WebSpace R (a * b).length) := by
  erw [Finsupp.linearCombination_single, one_smul, Finsupp.linearCombination_single, one_smul]

/-- Transporting a basis web along an equality of strand words. -/
theorem spider_cast_single (δ : R) {s s' : FreeMonoid Unit}
    (h : ((a1Spider R δ).W s : Type _) = (a1Spider R δ).W s') (hs : s = s')
    (m : CrossinglessMatching s.length) :
    cast h (Finsupp.single m 1 : WebSpace R s.length) =
      (Finsupp.single (m.cast (congrArg _ hs)) 1 : WebSpace R s'.length) := by
  subst hs; rfl

/-- `castLin` on a basis web. -/
theorem castLin_single {n n' : ℕ} (hn : n = n') (m : CrossinglessMatching n) :
    castLin R hn (Finsupp.single m 1) = Finsupp.single (m.cast hn) 1 := by
  simp [castLin]

/-- `rotateLin` on a basis web. -/
theorem rotateLin_single (n r : ℕ) (m : CrossinglessMatching n) :
    rotateLin R n r (Finsupp.single m 1) = Finsupp.single (rotate^[r] m) 1 := by
  simp [rotateLin]

/-- `capFront` on a basis web: the capped web, times `δ` if the cap closes a loop. -/
theorem capFront_single (δ : R) (k : ℕ) (m : CrossinglessMatching (k + 2)) :
    capFront R δ k (Finsupp.single m 1) =
      (if m.partner 0 = 1 then δ else 1) • Finsupp.single m.capMatching 1 := by
  simp [capFront]

/-- The spider rotation on a basis web. -/
theorem spider_rotate_single (δ : R) (a b : FreeMonoid Unit)
    (m : CrossinglessMatching (a * b).length) :
    (a1Spider R δ).rotate a b (Finsupp.single m 1) = (Finsupp.single ((rotate^[b.length] m).cast
      (by simp only [FreeMonoid.length_mul, add_comm])) 1 : WebSpace R (b * a).length) := by
  show castLin R _ (rotateLin R _ _ (Finsupp.single m 1)) = _
  rw [rotateLin_single, castLin_single]

/-- The spider stitch on a basis web. -/
theorem spider_stitch_single (δ : R) (a b : FreeMonoid Unit)
    (m : CrossinglessMatching (a * star a * b).length)
    (hn : (a * star a * b).length = a.length + a.length + b.length) :
    (a1Spider R δ).stitch a b (Finsupp.single m 1) = stitchLin R δ a.length b.length
      (Finsupp.single (m.cast hn) 1) := by
  show stitchLin R δ _ _ (castLin R _ (Finsupp.single m 1)) = _
  rw [castLin_single]

/-- Two transports compose. -/
theorem cast_cast' {n n' n'' : ℕ} (h : n = n') (h' : n' = n'') (m : CrossinglessMatching n) :
    (m.cast h).cast h' = m.cast (h.trans h') := by
  subst h h'; rfl

/-- The Temperley–Lieb composite of two basis webs `x ∈ B(ab)`, `y ∈ B(b* c)`: juxtapose, rotate
`|b b* c|` steps, stitch `|b|` strands, rotate `|a|` steps back. -/
theorem compose_single (δ : R) {a b c : FreeMonoid Unit} (x : CrossinglessMatching (a * b).length)
    (y : CrossinglessMatching (star b * c).length)
    (h₀ : (a * b).length + (star b * c).length = (a * (b * star b * c)).length)
    (h₁ : (a * (b * star b * c)).length = b.length + b.length + (c * a).length)
    (h₂ : (c * a).length = (a * c).length)
    (h₃ : (b * star b * (c * a)).length = b.length + b.length + (c * a).length)
    (M : CrossinglessMatching (b.length + b.length + (c * a).length))
    (hM : (rotate^[(b * star b * c).length] ((x.join y).cast h₀)).cast h₁ = M) :
    temperleyLiebComp R δ (Finsupp.single x 1 : WebSpace R _) (Finsupp.single y 1 : WebSpace R _) =
      castLin R h₂ (rotateLin R _ a.length (stitchLin R δ b.length (c * a).length
        (Finsupp.single M 1))) := by
  subst hM
  simp only [temperleyLiebComp, LinearSpiderData.compose, SpiderData.midStitch,
    LinearSpiderData.toSpiderData]
  erw [join_single, spider_cast_single _ _ (by simp only [mul_assoc])]
  simp only [spider_rotate_single]
  erw [spider_cast_single _ _ (by simp only [mul_assoc])]
  simp only [spider_stitch_single _ _ _ _ h₃, cast_cast']
  rfl

end Spider

/-- Two rainbows of `W(2, 2)` juxtaposed and rotated six steps, as the gluing produces it. -/
def glueRainbow₀ : CrossinglessMatching (s2.length + s2.length + (s2 * s2).length) :=
  (rotate^[(s2 * star s2 * s2).length] (((rainbow 2).join (rainbow 2)).cast
    (n' := (s2 * (s2 * star s2 * s2)).length) rfl)).cast rfl

/-- `glueRainbow₀` on `2 + 2 + 4` points. -/
def glueRainbow : CrossinglessMatching (2 + 2 + 4) := glueRainbow₀

/-- A cut path of the rainbow `0 ↔ 3, 1 ↔ 2` of `W(2, 2)` (`J = K = 2` strands) crossing both of
its strands: the piece on `J`'s side and the piece on `K`'s side are both rainbows of `W(2, 2)`, and
gluing them along the two crossed strands gives back the rainbow with no closed loop (for every
loop value `δ`). Kuperberg, Spiders for rank 2 Lie algebras, p. 9.
Catalogue: qt-def-minimal-cut-path. -/
def cutRainbow : CutPath s2 s2 (rainbow 2) where
  crossed := s2
  inner := rainbow 2
  outer := rainbow 2
  compose_eq δ := by
    refine (compose_single (a := s2) (b := s2) (c := s2) δ _ _ rfl rfl rfl rfl glueRainbow₀
      rfl).trans ?_
    show castLin ℤ (n := 4) (n' := 4) rfl (rotateLin ℤ 4 2 (stitchLin ℤ δ 2 4
      (Finsupp.single (α := CrossinglessMatching (2 + 2 + 4)) glueRainbow 1))) =
        Finsupp.single (α := CrossinglessMatching 4) (rainbow 2) 1
    simp only [stitchLin, capAt, LinearMap.comp_apply, castLin_single, rotateLin_single,
      capFront_single, map_smul, smul_smul]
    rw [if_neg (by decide +kernel), if_neg (by decide +kernel), one_mul, one_smul]
    refine congrArg (fun m => Finsupp.single m (1 : ℤ))
      (CrossinglessMatching.ext (funext fun i => ?_))
    revert i
    decide +kernel

/-- The determinant pairing `σ(v, w) = v₀w₁ − v₁w₀` on `ℚ²`. -/
def detPairing : LinearMap.BilinForm ℚ (Fin 2 → ℚ) :=
  LinearMap.mk₂ ℚ (fun v w => v 0 * w 1 - v 1 * w 0) (by intros; simp; ring)
    (by intros; simp; ring) (by intros; simp; ring) (by intros; simp; ring)

/-- The defining representation `V₁ = ℚ²` of `sl₂(ℚ)` as a graded self-dual representation: the
invariant form is the antisymmetric determinant pairing, so `V₁` sits in odd degree (Kuperberg's
example, `V_n` of `sl(2)` for `n` odd). Kuperberg, Spiders for rank 2 Lie algebras, p. 11.
Catalogue: qt-def-graded-self-dual-representation. -/
def v1GradedSelfDual : LieModule.GradedSelfDual ℚ (sl (Fin 2) ℚ) (Fin 2 → ℚ) where
  even := ⊥
  odd := ⊤
  isCompl := isCompl_bot_top
  form := detPairing
  nondegenerate := ⟨fun v h => by
      have h1 := h (Pi.single 1 1); have h0 := h (Pi.single 0 1)
      simp [detPairing] at h1 h0; ext i; fin_cases i <;> simp_all,
    fun w h => by
      have h1 := h (Pi.single 1 1); have h0 := h (Pi.single 0 1)
      simp [detPairing] at h1 h0; ext i; fin_cases i <;> simp_all⟩
  lie_invariant x v w := by
    obtain ⟨A, hA⟩ := x
    have htr : A 1 1 = -A 0 0 := by
      have h : Matrix.trace A = 0 := hA
      simp only [Matrix.trace, Matrix.diag, Fin.sum_univ_two] at h
      exact eq_neg_of_add_eq_zero_right h
    simp only [LieSubalgebra.coe_bracket_of_module, Matrix.lie_apply, detPairing,
      LinearMap.mk₂_apply, Matrix.mulVec, dotProduct, Fin.sum_univ_two]
    rw [htr]; ring
  symm_even v hv w hw := by rw [LieSubmodule.mem_bot] at hv hw; simp [hv, hw]
  antisymm_odd v _ w _ := by simp [detPairing]; ring
  even_odd v hv w _ := by rw [LieSubmodule.mem_bot] at hv; simp [hv]

end QT.Witnesses.Skein.Spider.TemperleyLieb
