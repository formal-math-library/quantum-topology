import Canon.AlgebraicTopology.CochainCup
import Canon.Lemmas.Links2.LocalCoefficients.Pairing
import Canon.Published2.LocalCoefficients.Cap.Sanity
import Canon.Published2.LocalCoefficients.Cup
import Canon.Published2.LocalCoefficients.OfRepresentation

/-!
# Tests for the cup product with local coefficients

The product rule for the coboundary, and the comparison with the cup product of singular cochains
with constant coefficients.
-/

namespace Published2.LocalCoefficients.CupTests

universe u v w w'

open CategoryTheory Simplicial
open scoped TensorProduct

variable {R : Type v} [CommRing R] {X : Type u} [TopologicalSpace X]
  {L : LocalSystem.{u, v, w} R X} {M : LocalSystem.{u, v, w'} R X}
  {N : LocalSystem.{u, v, max w w'} R X} (B : tensor L M ⟶ N)

/-- The paired values of two cochains on the faces of a simplex that are given by two maps of the
vertices. -/
noncomputable abbrev term {p q n : ℕ} (a : Cochain L p) (b : Cochain M q)
    (σ : C(stdSimplex ℝ (Fin (n + 1)), X)) (f : Fin (p + 1) → Fin (n + 1))
    (g : Fin (q + 1) → Fin (n + 1)) : N.obj ⟨σ (stdSimplex.vertex 0)⟩ :=
  (TensorProduct.mk R _ _).compr₂ (B.app ⟨σ (stdSimplex.vertex 0)⟩).hom
    (coalong L (simplexMap f) a σ) (coalong M (simplexMap g) b σ)

/-- The transport of a paired value. -/
theorem transport_term {p q m n : ℕ} (a : Cochain L p) (b : Cochain M q)
    (σ : C(stdSimplex ℝ (Fin (n + 1)), X)) (e : Fin (m + 1) → Fin (n + 1))
    (f : Fin (p + 1) → Fin (m + 1)) (g : Fin (q + 1) → Fin (m + 1)) :
    transport N σ (simplexMap e (stdSimplex.vertex 0)) (stdSimplex.vertex 0)
        (term B a b (σ.comp (simplexMap e)) f g) =
      term B a b σ (e ∘ f) (e ∘ g) := by
  have h := (ConcreteCategory.congr_hom (B.naturality (FundamentalGroupoid.fromPath (.mk
    ((segment (simplexMap e (stdSimplex.vertex 0)) (stdSimplex.vertex 0)).map σ.continuous))))
    (coalong L (simplexMap f) a (σ.comp (simplexMap e)) ⊗ₜ[R]
      coalong M (simplexMap g) b (σ.comp (simplexMap e))))
  refine h.symm.trans ?_
  rw [term, simplexMap_comp, simplexMap_comp, coalong_comp, coalong_comp]
  rfl

/-- A paired value for the first cochain moved along a map of the vertices. -/
theorem term_coalong_left {p p' q n : ℕ} (a : Cochain L p) (b : Cochain M q)
    (σ : C(stdSimplex ℝ (Fin (n + 1)), X)) (e : Fin (p + 1) → Fin (p' + 1))
    (f : Fin (p' + 1) → Fin (n + 1)) (g : Fin (q + 1) → Fin (n + 1)) :
    term B (coalong L (simplexMap e) a) b σ f g = term B a b σ (f ∘ e) g := by
  rw [term, term, simplexMap_comp, coalong_comp, LinearMap.comp_apply]

/-- A paired value for the second cochain moved along a map of the vertices. -/
theorem term_coalong_right {p q q' n : ℕ} (a : Cochain L p) (b : Cochain M q)
    (σ : C(stdSimplex ℝ (Fin (n + 1)), X)) (e : Fin (q + 1) → Fin (q' + 1))
    (f : Fin (p + 1) → Fin (n + 1)) (g : Fin (q' + 1) → Fin (n + 1)) :
    term B a (coalong M (simplexMap e) b) σ f g = term B a b σ f (g ∘ e) := by
  rw [term, term, simplexMap_comp, coalong_comp, LinearMap.comp_apply]

/-- **Product rule**: `δ(a ∪ b) = δa ∪ b + (-1)ᵖ a ∪ δb`. -/
theorem coboundary_cup {p q n : ℕ} (h : p + q = n) (a : Cochain L p) (b : Cochain M q) :
    coboundary N n (cup B h a b) =
      cup B (show p + 1 + q = n + 1 by omega) (coboundary L p a) b +
        (-1 : ℤ) ^ p • cup B (show p + (q + 1) = n + 1 by omega) a (coboundary M q b) := by
  funext σ
  have h1 : coboundary N n (cup B h a b) σ = ∑ i : Fin (n + 2), (-1 : ℤ) ^ (i : ℕ) •
      term B a b σ (fun k => i.succAbove ⟨k, by omega⟩) (fun k => i.succAbove ⟨p + k, by omega⟩) := by
    rw [coboundary, LinearMap.sum_apply, Finset.sum_apply]
    exact Finset.sum_congr rfl fun i _ => congrArg _ (transport_term B a b σ i.succAbove _ _)
  have h2 : cup B (show p + 1 + q = n + 1 by omega) (coboundary L p a) b σ =
      ∑ i : Fin (p + 2), (-1 : ℤ) ^ (i : ℕ) •
        term B a b σ (fun k => ⟨i.succAbove k, by omega⟩) (fun k => ⟨p + 1 + k, by omega⟩) := by
    rw [coboundary, LinearMap.sum_apply, map_sum, LinearMap.sum_apply, Finset.sum_apply]
    refine Finset.sum_congr rfl fun i _ => ?_
    rw [LinearMap.smul_apply, map_zsmul, LinearMap.smul_apply, Pi.smul_apply]
    exact congrArg _ (term_coalong_left B a b σ i.succAbove _ _)
  have h3 : cup B (show p + (q + 1) = n + 1 by omega) a (coboundary M q b) σ =
      ∑ j : Fin (q + 2), (-1 : ℤ) ^ (j : ℕ) •
        term B a b σ (fun k => ⟨k, by omega⟩) (fun k => ⟨p + j.succAbove k, by omega⟩) := by
    rw [coboundary, LinearMap.sum_apply, map_sum, Finset.sum_apply]
    refine Finset.sum_congr rfl fun j _ => ?_
    rw [LinearMap.smul_apply, map_zsmul, Pi.smul_apply]
    exact congrArg _ (term_coalong_right B a b σ j.succAbove _ _)
  rw [Pi.add_apply, Pi.smul_apply, h1, h2, h3, CapTests.sum_faces (by omega) (term B a b σ),
    pow_succ, mul_neg_one, neg_smul, neg_add_cancel_right]

/-! ### Examples -/

open AlgebraicTopology CapTests in
/-- Example. With constant coefficients the cup product is that of singular cochains. -/
theorem cup_constant {A : ModuleCat.{w} R} {A' : ModuleCat.{w'} R} {A'' : ModuleCat.{max w w'} R}
    (m : A →ₗ[R] A' →ₗ[R] A'') (p q : ℕ) (φ : (TopCat.toSSet.obj (TopCat.of X)) _⦋p⦌ → A)
    (ψ : (TopCat.toSSet.obj (TopCat.of X)) _⦋q⦌ → A')
    (s : (TopCat.toSSet.obj (TopCat.of X)) _⦋p + q⦌) :
    cup (pairing (L := constant X A) (M := constant X A') (N := constant X A'') (fun _ => m)
        fun _ _ _ => rfl) rfl (fun σ => φ ((simplexEquiv X p).symm σ))
        (fun σ => ψ ((simplexEquiv X q).symm σ)) (simplexEquiv X (p + q) s) =
      cochainCup m p q φ ψ s := by
  refine congrArg₂ (fun a b => m (φ a) (ψ b)) ?_ ?_
  · exact simplexEquiv_symm_comp (frontFace p (p + q)) _ (fun i =>
      show (i : ℕ) = min (i : ℕ) (p + q) by omega) s
  · exact simplexEquiv_symm_comp (backFace q (p + q)) _ (fun i =>
      show p + (i : ℕ) = p + q - (q - i) by omega) s

/-- Example. On the real line, the coordinate as a `0`-cochain and its coboundary, the length of a
path: their product takes the coordinate at the beginning of the path. -/
theorem cup_coordinate (σ : C(stdSimplex ℝ (Fin 2), ℝ)) :
    cup (pairing (L := constant ℝ (.of ℝ ℝ)) (M := constant ℝ (.of ℝ ℝ)) (N := constant ℝ (.of ℝ ℝ))
        (fun _ => LinearMap.mul ℝ ℝ) fun _ _ _ => rfl) (show 0 + 1 = 1 from rfl)
        (fun τ => τ (stdSimplex.vertex 0))
        (fun τ => τ (stdSimplex.vertex 1) - τ (stdSimplex.vertex 0)) σ =
      σ (stdSimplex.vertex 0) * (σ (stdSimplex.vertex 1) - σ (stdSimplex.vertex 0)) :=
  congrArg₂ (· * ·) (congrArg σ (stdSimplex.map_vertex _ _)) <| congrArg₂ (· - ·)
    (congrArg σ (stdSimplex.map_vertex _ _)) (congrArg σ (stdSimplex.map_vertex _ _))

/-- Example. On the real line, the square of the length: its value on a triangle is the product of
the lengths of the first two edges. -/
theorem cup_length (σ : C(stdSimplex ℝ (Fin 3), ℝ)) :
    cup (pairing (L := constant ℝ (.of ℝ ℝ)) (M := constant ℝ (.of ℝ ℝ)) (N := constant ℝ (.of ℝ ℝ))
        (fun _ => LinearMap.mul ℝ ℝ) fun _ _ _ => rfl) (show 1 + 1 = 2 from rfl)
        (fun τ => τ (stdSimplex.vertex 1) - τ (stdSimplex.vertex 0))
        (fun τ => τ (stdSimplex.vertex 1) - τ (stdSimplex.vertex 0)) σ =
      (σ (stdSimplex.vertex 1) - σ (stdSimplex.vertex 0)) *
        (σ (stdSimplex.vertex 2) - σ (stdSimplex.vertex 1)) :=
  congrArg₂ (· * ·)
    (congrArg₂ (· - ·) (congrArg σ (stdSimplex.map_vertex _ _)) (congrArg σ (stdSimplex.map_vertex _ _)))
    (congrArg₂ (· - ·) (congrArg σ (stdSimplex.map_vertex _ _)) (congrArg σ (stdSimplex.map_vertex _ _)))

/-- Example. An invariant bilinear form pairs the systems of two representations of the fundamental
group.  The product of two `1`-cochains has on a triangle the value of the form on the value of the
first cochain on the edge from `0` to `1` and the value of the second one on the edge from `1` to
`2`, on which the loop of the edge from `1` to `0` acts. -/
theorem cup_ofRepresentation {x₀ : X} {A : Type w} {A' : Type w'} [AddCommGroup A] [Module R A]
    [AddCommGroup A'] [Module R A'] {A'' : ModuleCat.{max w w'} R}
    (γ : ∀ x, Path.Homotopic.Quotient x₀ x) (ρ : Representation R (FundamentalGroup X x₀) A)
    (ρ' : Representation R (FundamentalGroup X x₀) A') (m : A →ₗ[R] A' →ₗ[R] A'')
    (hm : ∀ g a a', m (ρ g a) (ρ' g a') = m a a') (a : C(stdSimplex ℝ (Fin 2), X) → A)
    (a' : C(stdSimplex ℝ (Fin 2), X) → A') (σ : C(stdSimplex ℝ (Fin 3), X)) :
    cup (pairing (L := ofRepresentation γ ρ) (M := ofRepresentation γ ρ') (N := constant X A'')
        (fun _ => m) fun _ => hm _) (show 1 + 1 = 2 from rfl) a a' σ =
      m (a (σ.comp (simplexMap ![0, 1])))
        (transport (ofRepresentation γ ρ') σ (stdSimplex.vertex 1) (stdSimplex.vertex 0)
          (a' (σ.comp (simplexMap ![1, 2])))) := by
  have e : (fun i : Fin 2 => (⟨i, by omega⟩ : Fin 3)) = ![0, 1] := by decide
  have e' : (fun i : Fin 2 => (⟨1 + i, by omega⟩ : Fin 3)) = ![1, 2] := by decide
  let t (p : stdSimplex ℝ (Fin 3)) : A →ₗ[R] A :=
    transport (ofRepresentation γ ρ) σ p (stdSimplex.vertex 0)
  let t' (p : stdSimplex ℝ (Fin 3)) : A' →ₗ[R] A' :=
    transport (ofRepresentation γ ρ') σ p (stdSimplex.vertex 0)
  have h : t (simplexMap ![0, 1] (stdSimplex.vertex 0)) = LinearMap.id :=
    (congrArg t (stdSimplex.map_vertex _ _)).trans (transport_self _ _ _)
  have h' : t' (simplexMap ![1, 2] (stdSimplex.vertex 0)) = t' (stdSimplex.vertex 1) :=
    congrArg t' (stdSimplex.map_vertex _ _)
  change m (t (simplexMap _ (stdSimplex.vertex 0)) (a (σ.comp (simplexMap _))))
    (t' (simplexMap _ (stdSimplex.vertex 0)) (a' (σ.comp (simplexMap _)))) =
      m _ (t' (stdSimplex.vertex 1) _)
  rw [e, e', h, h', LinearMap.id_apply]

end Published2.LocalCoefficients.CupTests
