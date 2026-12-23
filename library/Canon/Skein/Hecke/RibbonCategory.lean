import Canon.Skein.Hecke.Identity
import Canon.Skein.Hecke.MarkovTrace
import Mathlib.RingTheory.Idempotents

open Finset

namespace YoungDiagram

def box : YoungDiagram := ⟨{(0, 0)}, fun a b h ha => by
    simp only [coe_singleton, Set.mem_singleton_iff] at ha ⊢
    subst ha; exact Prod.ext (Nat.le_zero.1 h.1) (Nat.le_zero.1 h.2)⟩

def rotatedComplement (N : ℕ) (μ : YoungDiagram) : YoungDiagram where
  cells := (range N ×ˢ range (μ.rowLen 0)).filter fun c =>
    (N - 1 - c.1, μ.rowLen 0 - 1 - c.2) ∉ μ
  isLowerSet a b h ha := by
    simp only [coe_filter, mem_product, mem_range, Set.mem_ofPred_eq] at ha ⊢
    have h1 := h.1; have h2 := h.2
    exact ⟨⟨by omega, by omega⟩, fun hb => ha.2 (μ.up_left_mem (by omega) (by omega) hb)⟩

def levelIndexSet (N K n : ℕ) : Set YoungDiagram :=
  {μ | μ ∈ admissible N K ∧ μ.cells.card ≤ n ∧ N ∣ n - μ.cells.card}

def branchingSet (N K : ℕ) (μ : YoungDiagram) : Set YoungDiagram :=
  {ν | ν ∈ admissible N K ∧ ((ν < μ ∧ (μ.cells \ ν.cells).card = 1) ∨
    (μ < ν ∧ ν.cells \ μ.cells = (range (N - 1)).image fun r => (r, μ.rowLen r)))}

def attachColumns (N l : ℕ) (μ : YoungDiagram) (hμ : μ.colLen 0 ≤ N) : YoungDiagram where
  cells := range N ×ˢ range l ∪ μ.cells.image fun c => (c.1, c.2 + l)
  isLowerSet a b h ha := by
    have h1 := h.1; have h2 := h.2
    simp only [coe_union, coe_product, coe_range, coe_image, Set.mem_union, Set.mem_prod,
      Set.mem_Iio, Set.mem_image, mem_coe, mem_cells] at ha ⊢
    rcases ha with ⟨ha1, ha2⟩ | ⟨⟨c1, c2⟩, hc, rfl⟩
    · exact .inl ⟨by omega, by omega⟩
    · by_cases hb : b.2 < l
      · have := mem_iff_lt_colLen.1 (μ.up_left_mem le_rfl (Nat.zero_le c2) hc)
        exact .inl ⟨by simp only at h1; omega, hb⟩
      · exact .inr ⟨(b.1, b.2 - l), μ.up_left_mem h1 (by simp only at h2; omega) hc,
          Prod.ext rfl (by simp only; omega)⟩

def attachedDiagram (N n : ℕ) (μ : YoungDiagram) (hμ : μ.colLen 0 ≤ N) : YoungDiagram :=
  attachColumns N ((n - μ.cells.card) / N) μ hμ

end YoungDiagram

open YoungDiagram

namespace Homfly

namespace SpecialRibbonGraph

variable {N : ℕ} {ℓ : FramedPoints}

def widePicture (β : GeometricBraid 2) : Set ((unitInterval → ℂ × ℝ) × Bool) :=
  (fun q => (fun u => (3 * (q.1 u).1 + 3 / 16, (q.1 u).2), q.2)) '' braidPicture β (-1) 1

noncomputable def clusterPicture (v : Circle) (ε : ℤˣ) (β : GeometricBraid 2) :
    Set ((unitInterval → ℂ × ℝ) × Bool) :=
  (fun q => (fun u => ((v : ℂ) * (if ε = 1 then (q.1 u).1 else starRingEnd ℂ (q.1 u).1),
    ((ε : ℤ) : ℝ) * (q.1 u).2), q.2)) '' widePicture β

def IsOneCrossing (v : Circle) (ε : ℤˣ) (p p' : ℂ) (R : SpecialRibbonGraph N ℓ ℓ) : Prop :=
  ∃ V : SpecialRibbonGraph N ℓ ℓ, V.IsVertical ∧
    IsLocalFamily ![R, V] ![clusterPicture v ε (.generator (n := 2) ⟨0, by decide⟩ true),
      clusterPicture v ε (.refl 2)] ∧
    ∀ b, (V.toFun (.inl (b, 0, ⟨1 / 2, by norm_num, by norm_num⟩))).1 ∉ ({p, p'} : Set ℂ) →
      pieceFlags (fun z => V.toFun (.inl (b, z))) false ⊆ R.flags

end SpecialRibbonGraph

structure LabelledFramedPoints (N K : ℕ) extends FramedPoints where
  label : points → YoungDiagram
  label_mem : ∀ p, label p ∈ admissible N K

namespace LabelledFramedPoints

variable {N K : ℕ} (α : LabelledFramedPoints N K)

noncomputable def slot (ε : ℝ) (z : Σ p : α.points, Fin (α.label p).cells.card) : ℂ :=
  z.1 + ((ε * ((2 * (z.2 : ℝ) + 1 - (α.label z.1).cells.card) / 2) : ℝ) : ℂ) *
    (α.direction z.1 : ℂ)

noncomputable def expansionScale : ℝ :=
  sInf ((fun p => 1 - ‖p‖) '' (α.points : Set ℂ) ∪
      (fun q : ℂ × ℂ => ‖q.1 - q.2‖) '' (α.points.offDiag : Set (ℂ × ℂ))) /
    (4 * (((∑ p, (α.label p).cells.card : ℕ) : ℝ) + 1))

open Classical in
noncomputable def expand : FramedPoints where
  points := (univ.image (α.slot α.expansionScale)).filter (‖·‖ < 1)
  norm_lt_one _ hp := (mem_filter.1 hp).2
  direction q := α.direction (mem_image.1 (mem_filter.1 q.2).1).choose.1
  sign q := α.sign (mem_image.1 (mem_filter.1 q.2).1).choose.1

noncomputable def single (μ : YoungDiagram) (hμ : μ ∈ admissible N K) :
    LabelledFramedPoints N K :=
  ⟨⟨{0}, by simp, fun _ => 1, fun _ => 1⟩, fun _ => μ, fun _ => hμ⟩

noncomputable def boxes (n : ℕ) (h : box ∈ admissible N K) : LabelledFramedPoints N K :=
  ⟨⟨(univ.image fun j : Fin n => (((2 * j + 1 - n : ℝ) / (2 * n) : ℝ) : ℂ)).filter
      (‖·‖ < 1), fun _ hp => (mem_filter.1 hp).2, fun _ => 1, fun _ => 1⟩,
    fun _ => box, fun _ => h⟩

end LabelledFramedPoints

open LabelledFramedPoints HeckeAlgebra

variable {k : Type*} [Field k] (x : kˣ) (N K : ℕ)

structure CompletedHeckeCategory where
  comp : ∀ ℓ₀ ℓ₁ ℓ₂ : FramedPoints,
    skeinModule x N ℓ₀ ℓ₁ →ₗ[k] skeinModule x N ℓ₁ ℓ₂ →ₗ[k] skeinModule x N ℓ₀ ℓ₂
  comp_skeinClass : ∀ ℓ₀ ℓ₁ ℓ₂ (R₁ : SpecialRibbonGraph N ℓ₀ ℓ₁) R₂ R,
    R₁.IsStacking R₂ R →
    comp ℓ₀ ℓ₁ ℓ₂ (skeinClass x R₁) (skeinClass x R₂) = skeinClass x R
  id_comp : ∀ ℓ ℓ' (f : skeinModule x N ℓ ℓ'),
    comp ℓ ℓ ℓ' (HeckeCategory.id x N ℓ) f = f
  comp_id : ∀ ℓ ℓ' (f : skeinModule x N ℓ ℓ'),
    comp ℓ ℓ' ℓ' f (HeckeCategory.id x N ℓ') = f
  comp_assoc : ∀ ℓ₀ ℓ₁ ℓ₂ ℓ₃ (f : skeinModule x N ℓ₀ ℓ₁) (g : skeinModule x N ℓ₁ ℓ₂)
    (h : skeinModule x N ℓ₂ ℓ₃),
    comp _ _ _ (comp _ _ _ f g) h = comp _ _ _ f (comp _ _ _ g h)
  clusterRep : ∀ (α : LabelledFramedPoints N K) (p : α.points),
    SlNParam x N (α.label p).cells.card →ₗ[k] skeinModule x N α.expand α.expand
  clusterRep_one : ∀ α p, clusterRep α p 1 = HeckeCategory.id x N α.expand
  clusterRep_mul : ∀ α p a b,
    comp _ _ _ (clusterRep α p a) (clusterRep α p b) = clusterRep α p (a * b)
  clusterRep_generator : ∀ α p i (R : SpecialRibbonGraph N α.expand α.expand),
    R.IsOneCrossing (α.direction p) (α.sign p)
      (α.slot α.expansionScale ⟨p, ⟨i, by have := i.2; omega⟩⟩)
      (α.slot α.expansionScale ⟨p, ⟨i + 1, by have := i.2; omega⟩⟩) →
    clusterRep α p (generator x N _ i) = skeinClass x R
  youngIdem : ∀ α : LabelledFramedPoints N K, skeinModule x N α.expand α.expand
  youngIdem_eq : ∀ α, youngIdem α = α.points.attach.toList.foldr
    (fun p f => comp _ _ _ (clusterRep α p (youngIdempotent x N (α.label p))) f)
    (HeckeCategory.id x N α.expand)
  heckeRep : ∀ n (h : box ∈ admissible N K),
    SlNParam x N n →ₗ[k] skeinModule x N (boxes n h).expand (boxes n h).expand
  heckeRep_one : ∀ n h, heckeRep n h 1 = HeckeCategory.id x N _
  heckeRep_mul : ∀ n h a b,
    comp _ _ _ (heckeRep n h a) (heckeRep n h b) = heckeRep n h (a * b)
  heckeRep_generator : ∀ n h (i : Fin (n - 1))
    (R : SpecialRibbonGraph N (boxes n h).expand (boxes n h).expand),
    R.IsOneCrossing 1 1 (((2 * i + 1 - n : ℝ) / (2 * n) : ℝ) : ℂ)
      (((2 * i + 3 - n : ℝ) / (2 * n) : ℝ) : ℂ) →
    heckeRep n h (generator x N n i) = skeinClass x R

namespace CompletedHeckeCategory

variable {x N K} (C : CompletedHeckeCategory x N K)

noncomputable def pairing {ℓ₀ : FramedPoints} (T : MarkovTrace x N ℓ₀) (ℓ₁ : FramedPoints) :
    skeinModule x N ℓ₀ ℓ₁ →ₗ[k] skeinModule x N ℓ₁ ℓ₀ →ₗ[k] k :=
  (C.comp ℓ₀ ℓ₁ ℓ₀).compr₂ T.toFun

noncomputable def hom (α β : LabelledFramedPoints N K) :
    Submodule k (skeinModule x N α.expand β.expand) :=
  LinearMap.range ((C.comp _ _ _).flip (C.youngIdem β) ∘ₗ C.comp _ _ _ (C.youngIdem α))

noncomputable def negligible (T : ∀ ℓ, MarkovTrace x N ℓ) (α β : LabelledFramedPoints N K) :
    Submodule k (C.hom α β) :=
  LinearMap.ker ((C.pairing (T α.expand) β.expand).compl₁₂
    (C.hom α β).subtype (C.hom β α).subtype)

abbrev purifiedHom (T : ∀ ℓ, MarkovTrace x N ℓ) (α β : LabelledFramedPoints N K) : Type _ :=
  C.hom α β ⧸ C.negligible T α β

end CompletedHeckeCategory

end Homfly

open Homfly Homfly.LabelledFramedPoints HeckeAlgebra

variable (N K : ℕ)

/-- A minimal central idempotent of a ring: it is not `0`, and the only central idempotents below it
are `0` and itself. -/
def IsMinimalCentralIdempotent {A : Type*} [Ring A] (e : A) : Prop :=
  IsIdempotentElem e ∧ e ∈ Set.center A ∧ e ≠ 0 ∧
    ∀ f, IsIdempotentElem f → f ∈ Set.center A → f * e = f → f = 0 ∨ f = e

/-- The decomposition of the unit of the endomorphism algebra `A` of `n` strands at level `K`, to
which `ρ` maps the Hecke algebra: the minimal central idempotents of `A`, each labelled by the
diagram `μ` of `YoungDiagram.levelIndexSet N K n` to which it belongs.  That is, `A` acts on Wenzl's
module of the diagram `YoungDiagram.attachedDiagram N n μ` with `n` boxes, the idempotents of the
Hecke algebra by Wenzl's operators, and `z μ` acts there as the identity.

In the source `A` is the algebra of endomorphisms of `n` in the modular category of `SU(N)` at level
`K`, and `z μ` is the part of the unit that passes through the object `μ`; the morphisms between `n`
and `μ` are Wenzl's module. -/
def IsLevelDecomposition {A : Type*} [Ring A] [Algebra ℂ A] {n : ℕ}
    (ρ : SlNParam (andersenUenoParameter N K) N n →ₐ[ℂ] A) (z : levelIndexSet N K n → A) : Prop :=
  OrthogonalIdempotents z ∧ (∀ μ, IsMinimalCentralIdempotent (z μ)) ∧ ∑ᶠ μ, z μ = 1 ∧
    ∀ μ : levelIndexSet N K n,
      ∃ Φ : A →ₐ[ℂ] Module.End ℂ (wenzlSpace N K (attachedDiagram N n μ μ.2.1.2.le) n),
        (∀ i, Φ (ρ (idempotent _ N n i)) = wenzlGenerator N K _ n i) ∧ Φ (z μ) = 1

/-- An isomorphism `Ψ_{n,μ}` of Hecke modules from `H_K^{SU(N)}(n, μ)` onto Wenzl's module of the
diagram `(μ)_n`, for every size `n` with `|μ| ≤ n` and `N ∣ n - |μ|`: `(μ)_n` is `μ` with
`(n - |μ|)/N` columns of height `N` attached. It intertwines the idempotents `e_i` of the Hecke
algebra.

See more: andersen-ueno-rt-from-cft p.12 -/
structure Homfly.WenzlIsomorphism (C : CompletedHeckeCategory (andersenUenoParameter N K) N K)
    (T : ∀ ℓ, MarkovTrace (andersenUenoParameter N K) N ℓ) (μ : YoungDiagram)
    (hμ : μ ∈ admissible N K) (h : box ∈ admissible N K) (n : ℕ)
    (hn : μ.cells.card ≤ n ∧ N ∣ n - μ.cells.card) where
  toLinearEquiv : C.purifiedHom T (boxes n h) (single μ hμ) ≃ₗ[ℂ]
    wenzlSpace N K (attachedDiagram N n μ hμ.2.le) n
  map_idempotent : ∀ i (f g : C.hom (boxes n h) (single μ hμ)),
    g.1 = C.comp _ _ _ (C.heckeRep _ h (idempotent (andersenUenoParameter N K) N _ i)) f.1 →
      toLinearEquiv (Submodule.Quotient.mk g) = wenzlGenerator N K
        (attachedDiagram N n μ hμ.2.le) _ i (toLinearEquiv (Submodule.Quotient.mk f))
