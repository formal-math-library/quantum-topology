import Canon.RepresentationTheory.Soergel.Diagrammatic.Graph
import Canon.RepresentationTheory.Soergel.Diagrammatic.JonesWenzl
import Canon.RepresentationTheory.Soergel.Demazure


universe u

open Module CategoryTheory MonoidalCategory TensorProduct

namespace CoxeterMatrix.Realization.SoergelGenerators

variable {B : Type u} {M : CoxeterMatrix B} {k h : Type*} [CommRing k] [AddCommGroup h]
  [Module k h] [Module.Free k h] [Module.Finite k h] {P : M.Realization k h}
  {C : Type*} [Category C] [MonoidalCategory C] [Preadditive C] [Linear k C]
  (G : P.SoergelGenerators C)

local notation "𝓡" => SymmetricAlgebra k (Dual k h)

structure FrobeniusRelations (s : B) : Prop where
  assoc : G.merge s ▷ G.obj s ≫ G.merge s = (α_ _ _ _).hom ≫ G.obj s ◁ G.merge s ≫ G.merge s
  coassoc : G.split s ≫ G.split s ▷ G.obj s = G.split s ≫ G.obj s ◁ G.split s ≫ (α_ _ _ _).inv
  unit : (λ_ _).inv ≫ G.startDot s ▷ G.obj s ≫ G.merge s = 𝟙 _
  unit' : (ρ_ _).inv ≫ G.obj s ◁ G.startDot s ≫ G.merge s = 𝟙 _
  counit : G.split s ≫ G.endDot s ▷ G.obj s ≫ (λ_ _).hom = 𝟙 _
  counit' : G.split s ≫ G.obj s ◁ G.endDot s ≫ (ρ_ _).hom = 𝟙 _
  zigzag : (λ_ _).inv ≫ G.cup s ▷ G.obj s ≫ (α_ _ _ _).hom ≫ G.obj s ◁ G.cap s ≫ (ρ_ _).hom = 𝟙 _
  zigzag' : (ρ_ _).inv ≫ G.obj s ◁ G.cup s ≫ (α_ _ _ _).inv ≫ G.cap s ▷ G.obj s ≫ (λ_ _).hom = 𝟙 _
  merge_twist : (ρ_ _).inv ≫ G.obj s ◁ G.cup s ≫ (α_ _ _ _).inv ≫ G.merge s ▷ G.obj s = G.split s
  merge_twist' : (λ_ _).inv ≫ G.cup s ▷ G.obj s ≫ (α_ _ _ _).hom ≫ G.obj s ◁ G.merge s = G.split s
  dot_twist : G.cup s ≫ G.obj s ◁ G.endDot s ≫ (ρ_ _).hom = G.startDot s
  dot_twist' : G.cup s ≫ G.endDot s ▷ G.obj s ≫ (λ_ _).hom = G.startDot s

def NeedleRelation (s : B) : Prop := G.split s ≫ G.merge s = 0

noncomputable def fusedDots {W : Type*} [Group W] (cs : CoxeterSystem M W) (s : B) (δ : 𝓡) :
    G.obj s ⟶ G.obj s :=
  G.polyLeft δ (G.obj s) - G.polyRight (P.polyAction cs (cs.simple s) δ) (G.obj s)

end CoxeterMatrix.Realization.SoergelGenerators

namespace CoxeterMatrix.Realization.SoergelGenerators

variable {k : Type*} [CommRing k] {n : ℕ} {P : (CoxeterMatrix.A n).Realization k (Fin (n + 1) → k)}
  {C : Type*} [Category C] [MonoidalCategory C] [Preadditive C] [Linear k C]
  (G : P.SoergelGenerators C)

local notation "x[" j "]" => SymmetricAlgebra.ι k _ (LinearMap.proj (R := k) (φ := fun _ ↦ k) j)

structure DotRelations
    (_hP : ∀ i, P.coroot i = Pi.single i.castSucc 1 - Pi.single i.succ 1 ∧
      P.root i = LinearMap.proj (R := k) (φ := fun _ ↦ k) i.castSucc -
        LinearMap.proj (R := k) (φ := fun _ ↦ k) i.succ)
    (i : Fin n) : Prop where
  brokenLine : G.endDot i ≫ G.startDot i =
    G.polyLeft x[i.castSucc] (G.obj i) - G.polyRight x[i.succ] (G.obj i)
  barbell : G.startDot i ≫ G.endDot i = G.boxGenerator i.castSucc - G.boxGenerator i.succ

structure PolynomialSlideRelations
    (_hP : ∀ i, P.coroot i = Pi.single i.castSucc 1 - Pi.single i.succ 1 ∧
      P.root i = LinearMap.proj (R := k) (φ := fun _ ↦ k) i.castSucc -
        LinearMap.proj (R := k) (φ := fun _ ↦ k) i.succ)
    (i : Fin n) : Prop where
  slide_add : G.polyLeft (x[i.castSucc] + x[i.succ]) (G.obj i) =
    G.polyRight (x[i.castSucc] + x[i.succ]) (G.obj i)
  slide_mul : G.polyLeft (x[i.castSucc] * x[i.succ]) (G.obj i) =
    G.polyRight (x[i.castSucc] * x[i.succ]) (G.obj i)
  slide_far (j : Fin (n + 1)) : j ≠ i.castSucc → j ≠ i.succ →
    G.polyLeft x[j] (G.obj i) = G.polyRight x[j] (G.obj i)

end CoxeterMatrix.Realization.SoergelGenerators

namespace CoxeterMatrix

variable {B : Type u} {M : CoxeterMatrix B} {R : Type*}

def GraphPiece.ofEq {a b a' b' : List B} (p : M.GraphPiece R a b) (ha : a = a') (hb : b = b') :
    M.GraphPiece R a' b' :=
  ha ▸ hb ▸ p

def GraphPiece.hexVertex (s t : B) (h : M s t = 3) : M.GraphPiece R [t, s, t] [s, t, s] :=
  (GraphPiece.vertex s t (by rintro rfl; rw [M.diagonal] at h; omega) (by omega)).ofEq
    (by show CoxeterSystem.alternatingWord s t (M s t) = _; rw [h]; rfl)
    (by show CoxeterSystem.alternatingWord t s (M t s) = _; rw [M.symmetric, h]; rfl)

def GraphPiece.crossVertex (s t : B) (h : M s t = 2) : M.GraphPiece R [s, t] [t, s] :=
  (GraphPiece.vertex s t (by rintro rfl; rw [M.diagonal] at h; omega) (by omega)).ofEq
    (by show CoxeterSystem.alternatingWord s t (M s t) = _; rw [h]; rfl)
    (by show CoxeterSystem.alternatingWord t s (M t s) = _; rw [M.symmetric, h]; rfl)

def threeColorLhs (a b c : B) (hab : M a b = 3) (hbc : M b c = 3) (hac : M a c = 2) :
    M.PlanarGraph R [a, c, b, c, a, b] [b, c, a, b, a, c] :=
  have hba : M b a = 3 := by rw [M.symmetric]; exact hab
  have hcb : M c b = 3 := by rw [M.symmetric]; exact hbc
  have hca : M c a = 2 := by rw [M.symmetric]; exact hac
  .layer [a] (GraphPiece.hexVertex b c hbc) [a, b] <|
  .layer [a, b, c] (GraphPiece.hexVertex a b hab) [] <|
  .layer [a, b] (GraphPiece.crossVertex c a hca) [b, a] <|
  .layer [] (GraphPiece.hexVertex b a hba) [c, b, a] <|
  .layer [b, a] (GraphPiece.hexVertex c b hcb) [a] <|
  .layer [b] (GraphPiece.crossVertex a c hac) [b, c, a] <|
  .layer [b, c, a, b] (GraphPiece.crossVertex c a hca) [] <|
  .id _

def threeColorRhs (a b c : B) (hab : M a b = 3) (hbc : M b c = 3) (hac : M a c = 2) :
    M.PlanarGraph R [a, c, b, c, a, b] [b, c, a, b, a, c] :=
  have hba : M b a = 3 := by rw [M.symmetric]; exact hab
  have hcb : M c b = 3 := by rw [M.symmetric]; exact hbc
  have hca : M c a = 2 := by rw [M.symmetric]; exact hac
  .layer [] (GraphPiece.crossVertex a c hac) [b, c, a, b] <|
  .layer [c, a, b] (GraphPiece.crossVertex c a hca) [b] <|
  .layer [c] (GraphPiece.hexVertex b a hba) [c, b] <|
  .layer [c, b, a] (GraphPiece.hexVertex c b hcb) [] <|
  .layer [c, b] (GraphPiece.crossVertex a c hac) [b, c] <|
  .layer [] (GraphPiece.hexVertex b c hbc) [a, b, c] <|
  .layer [b, c] (GraphPiece.hexVertex a b hab) [c] <|
  .id _

variable {k h : Type*} [CommRing k] [AddCommGroup h] [Module k h] [Module.Free k h]
  [Module.Finite k h]

end CoxeterMatrix

namespace CoxeterMatrix.Realization.SoergelGenerators

variable {B : Type u} {M : CoxeterMatrix B} {k h : Type*} [CommRing k] [AddCommGroup h]
  [Module k h] [Module.Free k h] [Module.Finite k h] {P : M.Realization k h}
  {C : Type*} [Category C] [MonoidalCategory C] [Preadditive C] [Linear k C]
  (G : P.SoergelGenerators C)

def ThreeColorAssociativity (a b c : B) (hab : M a b = 3) (hbc : M b c = 3) (hac : M a c = 2) :
    Prop :=
  (threeColorLhs (R := SymmetricAlgebra k (Dual k h)) a b c hab hbc hac).eval G =
    (threeColorRhs a b c hab hbc hac).eval G

end CoxeterMatrix.Realization.SoergelGenerators

namespace MvPolynomial

variable (k : Type*) [CommRing k] (n : ℕ)

local notation "𝓐" => MvPolynomial (Fin (n + 1)) k

noncomputable def adjacentForce (i : Fin n) : 𝓐 ⊗[k] 𝓐 →ₗ[k] 𝓐 ⊗[k] 𝓐 :=
  (TensorProduct.mk k 𝓐 𝓐).flip 1 ∘ₗ LinearMap.mul' k 𝓐 ∘ₗ
      LinearMap.lTensor 𝓐 (adjacentProjection k n i) +
    (TensorProduct.mk k 𝓐 𝓐).flip (X i.castSucc) ∘ₗ LinearMap.mul' k 𝓐 ∘ₗ
      LinearMap.lTensor 𝓐 (adjacentDemazure k n i)

abbrev ParabolicTensor (I : Set (Fin n)) : Type _ :=
  (𝓐 ⊗[k] 𝓐) ⧸ Ideal.span ((fun f ↦ f ⊗ₜ[k] (1 : 𝓐) - 1 ⊗ₜ f) '' (adjacentInvariants k n I))

noncomputable def distantToW (i j : Fin n) :
    (𝓐 ⊗[k] 𝓐) ⊗[k] 𝓐 →ₗ[k] ParabolicTensor k n {i, j} :=
  (Ideal.Quotient.mkₐ k _).toLinearMap ∘ₗ TensorProduct.lift
    (((LinearMap.mul k (𝓐 ⊗[k] 𝓐)).compl₂
      (Algebra.TensorProduct.includeRight (R := k) (A := 𝓐)).toLinearMap).comp
        (adjacentForce k n i))

noncomputable def adjacentWImages (i j : Fin n) (_hij : (j : ℕ) = i + 1) :
    ParabolicTensor k n {i, j} × ParabolicTensor k n {i, j} :=
  (Ideal.Quotient.mk _ ((X i.castSucc + X i.succ) ⊗ₜ 1 - 1 ⊗ₜ X j.succ),
    Ideal.Quotient.mk _ (1 ⊗ₜ (X i.succ + X j.succ) - X i.castSucc ⊗ₜ 1))

end MvPolynomial
