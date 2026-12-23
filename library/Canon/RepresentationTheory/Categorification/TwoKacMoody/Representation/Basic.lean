import Canon.RepresentationTheory.Categorification.TwoKacMoody.Representation.Data
import Canon.RepresentationTheory.Categorification.TwoKacMoody.TwoCategory.Basic
import Mathlib.CategoryTheory.Bicategory.Adjunction.Mate
import Mathlib.CategoryTheory.Bicategory.InducedBicategory
import Mathlib.CategoryTheory.Limits.Shapes.ZeroObjects
import Mathlib.CategoryTheory.Linear.FunctorCategory
import Mathlib.CategoryTheory.ObjectProperty.FullSubcategory


noncomputable section

open CategoryTheory Bicategory Limits

namespace TwoKacMoody

universe u w v u' v'

variable {I X Y : Type*} [AddCommGroup X] [AddCommGroup Y] {C : Matrix I I ℤ}
  (D : C.RootDatum X Y)

structure PrimeGeneratingData (B : Type u) [Bicategory.{w, v} B] extends GeneratingData D B where
  adjLeft (s : I) {μ ν : X} (h : μ + D.simpleRoot s = ν) : Bicategory.Adjunction (f s h) (e s h)

variable {D}

def evalTwo {k 𝒞 : Type*} [CommRing k] [Category 𝒞] [Preadditive 𝒞] [Linear k 𝒞] {g : 𝒞}
    (p : MvPolynomial (Fin 2) k) (u v : End g) : End g :=
  ∑ m ∈ p.support, p.coeff m • (u ^ m 0 * v ^ m 1)

def evalDividedDifference {k 𝒞 : Type*} [CommRing k] [Category 𝒞] [Preadditive 𝒞] [Linear k 𝒞]
    {g : 𝒞} (p : MvPolynomial (Fin 2) k) (y₁ y₂ y₃ : End g) : End g :=
  ∑ m ∈ p.support, ∑ c ∈ Finset.range (m 0), p.coeff m • (y₁ ^ (m 0 - 1 - c) * y₂ ^ m 1 * y₃ ^ c)

namespace GeneratingData

variable {B : Type u} [Bicategory.{w, v} B] (V : GeneratingData D B)

def sigma (s t : I) {μ l ρ ρ' : X} (h₁ : μ + D.simpleRoot t = l) (h₂ : μ + D.simpleRoot s = ρ)
    (h₃ : ρ + D.simpleRoot t = ρ') (h : l + D.simpleRoot s = ρ') :
    V.f t h₁ ≫ V.e s h₂ ⟶ V.e s h ≫ V.f t h₃ :=
  (ρ_ _).inv ≫ ((V.f t h₁ ≫ V.e s h₂) ◁ (V.adj t h₃).unit) ⊗≫
    (V.f t h₁ ◁ (V.tau t s h₂ h₃ h₁ h ▷ V.f t h₃)) ⊗≫
    ((V.adj t h₁).counit ▷ (V.e s h ≫ V.f t h₃)) ⊗≫ (λ_ _).hom

def rho [∀ a b : B, Preadditive (a ⟶ b)] (s : I) (l : X) :
    Mat_.mk (Option (Fin (-D.pairing (D.simpleCoroot s) l).toNat)) (fun a => a.elim
      (V.f s (sub_add_cancel l (D.simpleRoot s)) ≫ V.e s (sub_add_cancel l _)) fun _ => 𝟙 _) ⟶
    Mat_.mk (Option (Fin (D.pairing (D.simpleCoroot s) l).toNat))
      (fun b => b.elim (V.e s rfl ≫ V.f s rfl) fun _ => 𝟙 (V.obj l)) := fun a b =>
  match a, b with
  | none, none => V.sigma s s (sub_add_cancel l (D.simpleRoot s)) (sub_add_cancel l _) rfl rfl
  | none, some i => (V.f s (sub_add_cancel l (D.simpleRoot s)) ◁
      ((· ≫ V.x s (sub_add_cancel l (D.simpleRoot s)))^[i] (𝟙 _))) ≫
      (V.adj s (sub_add_cancel l (D.simpleRoot s))).counit
  | some j, none => (V.adj s rfl).unit ≫ ((· ≫ V.x s rfl)^[j] (𝟙 _) ▷ V.f s rfl)
  | some _, some _ => 0

def braidDiff [∀ a b : B, Preadditive (a ⟶ b)] (s t u : I) (μ : X) :
    V.e u (rfl : μ + D.simpleRoot u = _) ≫ V.e t rfl ≫
      V.e s (rfl : μ + D.simpleRoot u + D.simpleRoot t + D.simpleRoot s = _) ⟶
    V.e s (rfl : μ + D.simpleRoot s = _) ≫ V.e t rfl ≫ V.e u (by all_goals abel :
      μ + D.simpleRoot s + D.simpleRoot t + D.simpleRoot u =
        μ + D.simpleRoot u + D.simpleRoot t + D.simpleRoot s) :=
  ((V.e u (rfl : μ + D.simpleRoot u = _) ◁ V.tau s t (μ := μ + D.simpleRoot u) rfl rfl rfl
      (by all_goals abel)) ⊗≫
    (V.tau s u (μ := μ) rfl rfl rfl (by all_goals abel) ▷
      V.e t (by all_goals abel : μ + D.simpleRoot u + D.simpleRoot s + D.simpleRoot t =
        μ + D.simpleRoot u + D.simpleRoot t + D.simpleRoot s)) ⊗≫
    (V.e s (rfl : μ + D.simpleRoot s = _) ◁ V.tau t u (μ := μ + D.simpleRoot s)
      (ν₁ := μ + D.simpleRoot u + D.simpleRoot s)
      (ρ := μ + D.simpleRoot u + D.simpleRoot t + D.simpleRoot s) (by all_goals abel)
      (by all_goals abel) rfl _)) -
  ((α_ _ _ _).inv ≫ (V.tau t u (μ := μ) rfl rfl rfl (by all_goals abel) ▷
      V.e s (rfl : μ + D.simpleRoot u + D.simpleRoot t + D.simpleRoot s = _)) ⊗≫
    (V.e t (rfl : μ + D.simpleRoot t = _) ◁ V.tau s u (μ := μ + D.simpleRoot t)
      (ν₁ := μ + D.simpleRoot u + D.simpleRoot t) (ν₂ := μ + D.simpleRoot s + D.simpleRoot t)
      (ρ := μ + D.simpleRoot u + D.simpleRoot t + D.simpleRoot s) (by all_goals abel) rfl
      (by all_goals abel) _) ⊗≫
    (V.tau s t (μ := μ) (ν₂ := μ + D.simpleRoot s) (ρ := μ + D.simpleRoot s + D.simpleRoot t)
      rfl (add_right_comm _ _ _) rfl rfl ▷ V.e u _) ≫ (α_ _ _ _).hom)

open scoped Classical in
/-- The two requirements that make generating data a 2-representation with parameters `Q` on a
`k`-linear bicategory: the four quiver Hecke relations between the dots and the crossings, and the
invertibility of the 2-arrows `ρ_{s,λ}` and, for `s ≠ t`, `σ_{st}`.

See more: rouquier-2-kac-moody p.46
See more: rouquier-2-kac-moody p.47
See more: rouquier-2-kac-moody p.47
Convention: `B` is any bicategory with `k`-linear categories of 1-arrows; the set of indices need not be finite; composites are written in diagrammatic order, so relation (3) is the vanishing or the divided difference of the two sides `braidDiff`. -/
structure IsTwoRepresentation {k : Type*} [CommRing k] (Q : ParameterMatrix C k)
    [∀ a b : B, Preadditive (a ⟶ b)] [∀ a b : B, Linear k (a ⟶ b)] : Prop where
  quadratic (s t : I) {μ ν₁ ν₂ ρ : X} (h₁ : μ + D.simpleRoot t = ν₁) (h₂ : ν₁ + D.simpleRoot s = ρ)
    (h₃ : μ + D.simpleRoot s = ν₂) (h₄ : ν₂ + D.simpleRoot t = ρ) :
    V.tau t s h₃ h₄ h₁ h₂ ≫ V.tau s t h₁ h₂ h₃ h₄ = evalTwo (Q s t) (V.x s h₃ ▷ V.e t h₄)
      (V.e s h₃ ◁ V.x t h₄)
  braid (s t u : I) (μ : X) (h : s ≠ u) : V.braidDiff s t u μ = 0
  braid_self (s t : I) (μ : X) : V.braidDiff s t s μ = evalDividedDifference (Q s t)
    (V.e s (rfl : μ + D.simpleRoot s = _) ◁ V.e t rfl ◁ V.x s rfl)
    (V.e s (rfl : μ + D.simpleRoot s = _) ◁ (V.x t rfl ▷ V.e s rfl))
    (V.x s (rfl : μ + D.simpleRoot s = _) ▷ _)
  dot_left (s t : I) {μ ν₁ ν₂ ρ : X} (h₁ : μ + D.simpleRoot t = ν₁) (h₂ : ν₁ + D.simpleRoot s = ρ)
    (h₃ : μ + D.simpleRoot s = ν₂) (h₄ : ν₂ + D.simpleRoot t = ρ) :
    (V.e t h₁ ◁ V.x s h₂) ≫ V.tau s t h₁ h₂ h₃ h₄ - V.tau s t h₁ h₂ h₃ h₄ ≫ (V.x s h₃ ▷ V.e t h₄) =
      if hst : s = t then eqToHom (by subst hst h₁ h₃; rfl) else 0
  dot_right (s t : I) {μ ν₁ ν₂ ρ : X} (h₁ : μ + D.simpleRoot t = ν₁) (h₂ : ν₁ + D.simpleRoot s = ρ)
    (h₃ : μ + D.simpleRoot s = ν₂) (h₄ : ν₂ + D.simpleRoot t = ρ) :
    (V.x t h₁ ▷ V.e s h₂) ≫ V.tau s t h₁ h₂ h₃ h₄ - V.tau s t h₁ h₂ h₃ h₄ ≫ (V.e s h₃ ◁ V.x t h₄) =
      -(if hst : s = t then eqToHom (by subst hst h₁ h₃; rfl) else 0)
  isIso_rho (s : I) (l : X) : IsIso (V.rho s l)
  isIso_sigma (s t : I) (hst : s ≠ t) {μ l ρ ρ' : X} (h₁ : μ + D.simpleRoot t = l)
    (h₂ : μ + D.simpleRoot s = ρ) (h₃ : ρ + D.simpleRoot t = ρ') (h : l + D.simpleRoot s = ρ') :
    IsIso (V.sigma s t h₁ h₂ h₃ h)

def candidateCounit [∀ a b : B, Preadditive (a ⟶ b)] (s : I) (l : X) [IsIso (V.rho s l)] :
    V.e s (rfl : l + D.simpleRoot s = _) ≫ V.f s rfl ⟶ 𝟙 (V.obj l) :=
  if h : 0 ≤ D.pairing (D.simpleCoroot s) l then
    ((-1 : ℤ) ^ (D.pairing (D.simpleCoroot s) l + 1).natAbs) •
      (inv (V.rho s l) none none ≫ (V.f s (sub_add_cancel l (D.simpleRoot s)) ◁
        ((· ≫ V.x s (sub_add_cancel l (D.simpleRoot s)))^[(D.pairing (D.simpleCoroot s) l).toNat]
          (𝟙 _))) ≫ (V.adj s (sub_add_cancel l (D.simpleRoot s))).counit)
  else ((-1 : ℤ) ^ (D.pairing (D.simpleCoroot s) l + 1).natAbs) •
    inv (V.rho s l) none (some ⟨(-D.pairing (D.simpleCoroot s) l).toNat - 1, by
      generalize D.pairing (D.simpleCoroot s) l = n at h ⊢; omega⟩)

end GeneratingData

namespace ActionData

variable {B : Type u} [Bicategory.{w, v} B]

def ePow (V : ActionData D B) (s : I) :
    (n : ℕ) → {μ ν : X} → μ + n • D.simpleRoot s = ν → (V.obj μ ⟶ V.obj ν)
  | 0, _, _, h => eqToHom (congrArg V.obj (by simpa only [zero_smul, add_zero] using h))
  | n + 1, μ, _, h => V.ePow s n (rfl : μ + n • D.simpleRoot s = _) ≫
      V.e s (by rw [← h, succ_nsmul, add_assoc])

def fPow (V : ActionData D B) (s : I) :
    (n : ℕ) → {μ ν : X} → μ + n • D.simpleRoot s = ν → (V.obj ν ⟶ V.obj μ)
  | 0, _, _, h => eqToHom (congrArg V.obj (by simpa only [zero_smul, add_zero] using h.symm))
  | n + 1, μ, _, h => V.f s (by rw [← h, succ_nsmul, add_assoc]) ≫
      V.fPow s n (rfl : μ + n • D.simpleRoot s = _)

def IsIntegrable (V : ActionData D Cat.{v', u'}) : Prop :=
  ∀ (s : I) (l : X) (M : V.obj l), ∃ n : ℕ, IsZero ((V.ePow s n rfl).toFunctor.obj M) ∧
    IsZero ((V.fPow s n (sub_add_cancel l (n • D.simpleRoot s))).toFunctor.obj M)

def lowestWeight (V : ActionData D Cat.{v', u'}) (l : X) : ObjectProperty (V.obj l) :=
  fun M => ∀ s : I, IsZero ((V.f s (sub_add_cancel l (D.simpleRoot s))).toFunctor.obj M)

def opposite (V : ActionData D Cat.{v', u'}) : ActionData D Cat.{v', u'} where
  obj l := Cat.of (V.obj (-l))ᵒᵖ
  e s {μ ν} h := (V.f s (by rw [← h]; abel : -ν + D.simpleRoot s = -μ)).toFunctor.op.toCatHom
  f s {μ ν} h := (V.e s (by rw [← h]; abel : -ν + D.simpleRoot s = -μ)).toFunctor.op.toCatHom

def IsBoundedBelow (V : ActionData D Cat.{v', u'}) : Prop :=
  ∃ n : ℕ, ∀ L : List X, L.IsChain (fun a b => D.DominanceLE b a ∧ ¬ D.DominanceLE a b) →
    (∀ μ ∈ L, -μ ∈ D.dominantWeights ∧ ∃ M : V.obj μ, ¬ IsZero M) → L.length ≤ n

end ActionData

def PrimeGeneratingData.iota {B : Type u} [Bicategory.{w, v} B] [∀ a b : B, Preadditive (a ⟶ b)]
    (V : PrimeGeneratingData D B) : PrimeGeneratingData D B where
  obj l := V.obj (-l)
  e s {μ ν} h := V.f s (by rw [← h]; abel : -ν + D.simpleRoot s = -μ)
  f s {μ ν} h := V.e s (by rw [← h]; abel : -ν + D.simpleRoot s = -μ)
  x s {μ ν} h := have H : -ν + D.simpleRoot s = -μ := (by rw [← h]; abel)
    conjugateEquiv (V.adj s H) (V.adj s H) (V.x s H)
  tau s t {μ ν₁ ν₂ ρ} h₁ h₂ h₃ h₄ :=
    have H₁ : -ρ + D.simpleRoot t = -ν₂ := (by rw [← h₄]; abel)
    have H₂ : -ν₂ + D.simpleRoot s = -μ := (by rw [← h₃]; abel)
    have H₃ : -ρ + D.simpleRoot s = -ν₁ := (by rw [← h₂]; abel)
    have H₄ : -ν₁ + D.simpleRoot t = -μ := (by rw [← h₁]; abel)
    Neg.neg (conjugateEquiv ((V.adj s H₃).comp (V.adj t H₄)) ((V.adj t H₁).comp (V.adj s H₂))
      (V.tau s t H₁ H₂ H₃ H₄))
  adj s {μ ν} h := V.adjLeft s (by rw [← h]; abel : -ν + D.simpleRoot s = -μ)
  adjLeft s {μ ν} h := V.adj s (by rw [← h]; abel : -ν + D.simpleRoot s = -μ)

structure PrimeGeneratingData.IsPrimeTwoRepresentation {B : Type u} [Bicategory.{w, v} B]
    {k : Type*} [CommRing k] (Q : ParameterMatrix C k) [∀ a b : B, Preadditive (a ⟶ b)]
    [∀ a b : B, Linear k (a ⟶ b)] (V : PrimeGeneratingData D B) : Prop where
  isTwoRepresentation : V.IsTwoRepresentation Q
  adjLeft_counit (s : I) (l : X) :
    (V.adjLeft s (rfl : l + D.simpleRoot s = _)).counit =
      haveI := isTwoRepresentation.isIso_rho s l; V.candidateCounit s l

inductive HeckeType (k : Type*)
  |   affine (q : k)
  |   degenerate
  |   nil

def sl2TauDenominator {k 𝒱 : Type*} [CommRing k] [Category 𝒱] [Preadditive 𝒱] [Linear k 𝒱]
    (E : 𝒱 ⥤ 𝒱) (X' : E ⟶ E) : HeckeType k → (E ⋙ E ⟶ E ⋙ E)
  | .affine q => q • Functor.whiskerRight X' E - Functor.whiskerLeft E X'
  | .degenerate => Functor.whiskerRight X' E - Functor.whiskerLeft E X' + 𝟙 _
  | .nil => 𝟙 _

def sl2Tau {k 𝒱 : Type*} [CommRing k] [Category 𝒱] [Preadditive 𝒱] [Linear k 𝒱] (E : 𝒱 ⥤ 𝒱)
    (X' : E ⟶ E) (T : E ⋙ E ⟶ E ⋙ E) (c : HeckeType k) [IsIso (sl2TauDenominator E X' c)] :
    E ⋙ E ⟶ E ⋙ E :=
  (T - match c with | .affine q => q • 𝟙 _ | .degenerate => 𝟙 _ | .nil => 0) ≫
    inv (sl2TauDenominator E X' c)

variable {k : Type*} [CommRing k] (Q : ParameterMatrix C k)

end TwoKacMoody
