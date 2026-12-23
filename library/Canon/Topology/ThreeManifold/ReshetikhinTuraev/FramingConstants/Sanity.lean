import Canon.Topology.ThreeManifold.ReshetikhinTuraev.FramingConstants
import Canon.Models.ToricCodeDatum

noncomputable section

open CategoryTheory MonoidalCategory Limits RibbonCategory
open PointedFusion PointedFusion.GMat
open scoped PointedFusion.HMat PointedFusion.GMat

namespace FramingConstantCheck

section GMat

variable {A : Type} [AddCommGroup A] [Fintype A] [DecidableEq A] {σ : SignForm A}

omit [Fintype A] in
/-- The quantum trace of the twist of a simple object of degree `g` is `σ(g, g)`.

See more: Walker, On Witten's 3-manifold invariants (1991), §8, proof of (8.19) (printed p. 82;
pdf p. 83).
Catalogue: qt-con-reshetikhin-turaev-invariant-3. -/
theorem qtrace_twist_hom (Y : GMat σ) [Simple Y] (y : Y.X.ι) :
    qtrace (BalancedCategory.twist Y).hom = bc σ (Y.deg y) (Y.deg y) := by
  rw [qtrace_eq, twist_hom_val,
    Fintype.sum_eq_single y (fun a ha => absurd (label_unique Y y a) ha)]
  simp [HMat.wperm]

omit [Fintype A] in
/-- The quantum trace of the inverse twist of a simple object of degree `g` is `σ(g, g)`.

See more: Walker, On Witten's 3-manifold invariants (1991), §8, proof of (8.19) (printed p. 82;
pdf p. 83).
Catalogue: qt-con-reshetikhin-turaev-invariant-3. -/
theorem qtrace_twist_inv (Y : GMat σ) [Simple Y] (y : Y.X.ι) :
    qtrace (BalancedCategory.twist Y).inv = bc σ (Y.deg y) (Y.deg y) := by
  rw [qtrace_eq, show (BalancedCategory.twist Y).inv.1 =
      HMat.wperm id (fun a => bc σ (Y.deg a) (Y.deg a)) from rfl,
    Fintype.sum_eq_single y (fun a ha => absurd (label_unique Y y a) ha)]
  simp [HMat.wperm]

/-- On `GMat σ`, `C₊ = X⁻¹ Σ_g σ(g, g)`: each simple class has dimension `1` and twist `σ(g, g)`.
See more: Walker, On Witten's 3-manifold invariants (1991), §8, proof of (8.19) (printed p. 82;
pdf p. 83).
Catalogue: qt-con-reshetikhin-turaev-invariant-3. -/
theorem framingConstantPlus_gMat (X : {X : ℂ // X ^ 2 = globalDim (GMat σ)}) :
    framingConstantPlus X = X.1⁻¹ * ∑ g : A, bc σ g g := by
  unfold framingConstantPlus
  rw [← finsum_comp_equiv classEquiv, finsum_eq_sum_of_fintype, Finset.mul_sum]
  refine Finset.sum_congr rfl fun g _ => ?_
  have := (classEquiv (σ := σ) g).2
  rw [qdim_simple, qtrace_twist_hom _ (Classical.choice (nonempty_label _))]
  have h : ((classEquiv (σ := σ) g).1.out).deg (Classical.choice (nonempty_label _)) = g :=
    cdeg_cls g
  rw [h, one_div]

/-- On `GMat σ`, `C₋ = X⁻¹ Σ_g σ(g, g)` (the twist squares to the identity there).
See more: Walker, On Witten's 3-manifold invariants (1991), §8, proof of (8.19) (printed p. 82;
pdf p. 83).
Catalogue: qt-con-reshetikhin-turaev-invariant-3. -/
theorem framingConstantMinus_gMat (X : {X : ℂ // X ^ 2 = globalDim (GMat σ)}) :
    framingConstantMinus X = X.1⁻¹ * ∑ g : A, bc σ g g := by
  unfold framingConstantMinus
  rw [← finsum_comp_equiv classEquiv, finsum_eq_sum_of_fintype, Finset.mul_sum]
  refine Finset.sum_congr rfl fun g _ => ?_
  have := (classEquiv (σ := σ) g).2
  rw [qdim_simple, qtrace_twist_inv _ (Classical.choice (nonempty_label _))]
  have h : ((classEquiv (σ := σ) g).1.out).deg (Classical.choice (nonempty_label _)) = g :=
    cdeg_cls g
  rw [h, one_div]

end GMat

open ToricCodeDatum

/-- The rank of the toric code: four simple classes.
See more: Walker, On Witten's 3-manifold invariants (1991), §8, unnumbered (printed p. 78;
pdf p. 79).
Catalogue: qt-con-reshetikhin-turaev-invariant-3. -/
theorem toric_rank : Nat.card (SimpleClass ToricCode) = 4 := by
  rw [← Nat.card_congr (classEquiv (σ := toricSign)), Nat.card_eq_fintype_card,
    Fintype.card_prod, ZMod.card]

/-- The toric code's `Σ_i d_i²` is `4`.
See more: Walker, On Witten's 3-manifold invariants (1991), §8, unnumbered (printed p. 78;
pdf p. 79).
Catalogue: qt-con-reshetikhin-turaev-invariant-3. -/
theorem toric_globalDim : globalDim ToricCode = 4 := by
  rw [globalDim_eq_card, Fintype.card_prod, ZMod.card]
  norm_num

/-- The root `X = 2` of the toric code's `Σ_i d_i² = 4`.

See more: Walker, On Witten's 3-manifold invariants (1991), §8, unnumbered (printed p. 78;
pdf p. 79).
Catalogue: qt-con-reshetikhin-turaev-invariant-3. -/
def toricRoot : {X : ℂ // X ^ 2 = globalDim ToricCode} :=
  ⟨2, by rw [toric_globalDim]; norm_num⟩

/-- `Σ_g σ(g, g) = 1 + 1 + 1 - 1 = 2` for the toric-code bicharacter.

See more: Walker, On Witten's 3-manifold invariants (1991), §8, proof of (8.19) (printed p. 82;
pdf p. 83).
Catalogue: qt-con-reshetikhin-turaev-invariant-3. -/
theorem toric_twistSum : ∑ g : ZMod 2 × ZMod 2, bc toricSign g g = 2 := by
  simp only [Fintype.sum_prod_type, sum_zmod2, bc, toricSign]
  norm_num

/-- At the toric code with `X = 2`, `C₊ = 1`: not `2` (the weight is `d_i / X`, not `d_i`), and
not `Σ d_i² / X = 2` (the twist enters).
See more: Walker, On Witten's 3-manifold invariants (1991), §8, proof of (8.19) (printed p. 82;
pdf p. 83).
Catalogue: qt-con-reshetikhin-turaev-invariant-3. -/
theorem toric_framingConstantPlus : framingConstantPlus toricRoot = 1 := by
  rw [framingConstantPlus_gMat, toric_twistSum]
  norm_num [toricRoot]

/-- At the toric code with `X = 2`, `C₋ = 1`.
See more: Walker, On Witten's 3-manifold invariants (1991), §8, proof of (8.19) (printed p. 82;
pdf p. 83).
Catalogue: qt-con-reshetikhin-turaev-invariant-3. -/
theorem toric_framingConstantMinus : framingConstantMinus toricRoot = 1 := by
  rw [framingConstantMinus_gMat, toric_twistSum]
  norm_num [toricRoot]

/-- Walker's (8.22) `C₊ C₋ = 1` at the toric code (a modular category), with `X = 2`.
See more: Walker, On Witten's 3-manifold invariants (1991), §8, (8.22) (printed p. 85;
pdf p. 86).
Catalogue: qt-con-reshetikhin-turaev-invariant-3. -/
theorem toric_framingConstant_mul :
    framingConstantPlus toricRoot * framingConstantMinus toricRoot = 1 := by
  rw [toric_framingConstantPlus, toric_framingConstantMinus, one_mul]

/-- The toric code's Gauss sum `p₊ = Σ_i d_i² θ_i = 2`.
See more: Walker, On Witten's 3-manifold invariants (1991), §8, proof of (8.19) (printed p. 82;
pdf p. 83).
Catalogue: qt-con-reshetikhin-turaev-invariant-3. -/
theorem toric_gaussSum : gaussSum ToricCode = 2 := by
  unfold gaussSum
  rw [← finsum_comp_equiv (classEquiv (σ := toricSign)), finsum_eq_sum_of_fintype,
    ← toric_twistSum]
  refine Finset.sum_congr rfl fun g _ => ?_
  have := (classEquiv (σ := toricSign) g).2
  rw [qdim_simple, twistScalar_simple _ (Classical.choice (nonempty_label _))]
  have h : ((classEquiv (σ := toricSign) g).1.out).deg (Classical.choice (nonempty_label _)) =
    g := cdeg_cls g
  rw [h, one_pow, one_mul]

/-- At the toric code, `C₊ = p₊ / X`: the constant is the Gauss sum divided by the chosen root.
See more: Walker, On Witten's 3-manifold invariants (1991), §8, proof of (8.19) (printed p. 82;
pdf p. 83).
Catalogue: qt-con-reshetikhin-turaev-invariant-3. -/
theorem toric_framingConstantPlus_eq_gaussSum :
    framingConstantPlus toricRoot = gaussSum ToricCode / toricRoot.1 := by
  rw [toric_framingConstantPlus, toric_gaussSum]
  norm_num [toricRoot]

/-- With the other root `X = -2` the constants change sign: `C₊ = -1`, and still `C₊ C₋ = 1`.
The choice of the root is data.
See more: Walker, On Witten's 3-manifold invariants (1991), §8, unnumbered (printed p. 78;
pdf p. 79).
Catalogue: qt-con-reshetikhin-turaev-invariant-3. -/
theorem toric_framingConstant_negRoot :
    framingConstantPlus (⟨-2, by rw [toric_globalDim]; norm_num⟩ :
        {X : ℂ // X ^ 2 = globalDim ToricCode}) = -1 ∧
      framingConstantPlus (⟨-2, by rw [toric_globalDim]; norm_num⟩ :
          {X : ℂ // X ^ 2 = globalDim ToricCode}) *
        framingConstantMinus (⟨-2, by rw [toric_globalDim]; norm_num⟩ :
          {X : ℂ // X ^ 2 = globalDim ToricCode}) = 1 := by
  rw [framingConstantPlus_gMat, framingConstantMinus_gMat, toric_twistSum]
  norm_num

/-- The bicharacter `σ(x, y) = (-1)^{xy}` on `ℤ/2`.

See more: Walker, On Witten's 3-manifold invariants (1991), §8, (8.10) (printed p. 77;
pdf p. 78).
Catalogue: qt-con-reshetikhin-turaev-invariant-3. -/
def oddSign : SignForm (ZMod 2) where
  b x y := if x = 1 ∧ y = 1 then -1 else 1
  add_left := by decide
  add_right := by decide
  sq := by decide
  two := by decide

/-- Every entry of the double braiding of simple objects over `oddSign` is `1`: the `S`-matrix is
degenerate, so this ribbon category is not modular.
See more: Walker, On Witten's 3-manifold invariants (1991), §8, (8.10) (printed p. 77;
pdf p. 78).
Catalogue: qt-con-reshetikhin-turaev-invariant-3. -/
theorem oddSign_monodromy (g h : ZMod 2) : bc oddSign g h * bc oddSign h g = 1 := by
  have h' : oddSign.b g h * oddSign.b h g = 1 := by revert g h; decide
  simp only [bc]
  exact_mod_cast h'

/-- The root `X = √2` of `Σ_i d_i² = 2` for the model over `oddSign`.

See more: Walker, On Witten's 3-manifold invariants (1991), §8, unnumbered (printed p. 78;
pdf p. 79).
Catalogue: qt-con-reshetikhin-turaev-invariant-3. -/
def oddRoot : {X : ℂ // X ^ 2 = globalDim (GMat oddSign)} :=
  ⟨(Real.sqrt 2 : ℂ), by
    rw [globalDim_eq_card, ZMod.card, ← Complex.ofReal_pow, Real.sq_sqrt (by norm_num)]
    norm_num⟩

/-- Non-example: over `oddSign` the constant `C₊` is `0`, so Walker's `C₊ ≠ 0`, which Walker
draws from the condition (8.10), fails without that condition; a reading without the twist would
give `√2`.
See more: Walker, On Witten's 3-manifold invariants (1991), §8, proof of (8.19) (printed p. 82;
pdf p. 83).
Catalogue: qt-con-reshetikhin-turaev-invariant-3. -/
theorem oddSign_framingConstantPlus : framingConstantPlus oddRoot = 0 := by
  rw [framingConstantPlus_gMat]
  simp [sum_zmod2, bc, oddSign]

/-- Non-example: over `oddSign`, `C₊ C₋ = 0`, so Walker's (8.22) `C₊ C₋ = 1` does not hold for
every ribbon category; it rests on Walker's conditions for a modular Hopf algebra.
See more: Walker, On Witten's 3-manifold invariants (1991), §8, (8.22) (printed p. 85;
pdf p. 86).
Catalogue: qt-con-reshetikhin-turaev-invariant-3. -/
theorem oddSign_framingConstant_mul :
    framingConstantPlus oddRoot * framingConstantMinus oddRoot = 0 := by
  rw [oddSign_framingConstantPlus, zero_mul]

end FramingConstantCheck
