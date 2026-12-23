import Canon.Topology.Category.CompactlyGenerated.Closed
import Canon.Topology.Category.CompactlyGenerated.Pointed
import Mathlib.CategoryTheory.Comma.Over.Basic
import Mathlib.CategoryTheory.Monoidal.Braided.Basic
import Mathlib.CategoryTheory.Monoidal.Subcategory
import Mathlib.Topology.Compactification.OnePoint.Basic

/-!
# The smash product of based k-spaces

The smash product `A ∧ B` is the k-product with the wedge collapsed. This file gives it on
objects and maps, with the functions underlying the associativity, unit and symmetry
isomorphisms, and the based mapping space with the currying functions of the exponential law.

## Main definitions

* `KTopStar.Obj`, `KTopStar.TObj`: based k-spaces, and the weak Hausdorff ones.
* `KTopStar.smash`, `KTopStar.smashMap`, `KTopStar.S0`: the smash product and its unit.
* `KTopStar.FStar`: the based mapping space.
-/

universe u

open CategoryTheory MonoidalCategory KTop Topology OnePoint

namespace KTopStar

/-- Based k-spaces: k-spaces under the point. No separation is asked; `KTopStar.TObj` is the
full subcategory of the weak Hausdorff ones. -/
abbrev Obj : Type (u + 1) := Under (Pt.{u})

/-- The basepoint of a based k-space. -/
abbrev base (A : Obj.{u}) : A.right := ap A.hom PUnit.unit

/-- A based object from a k-space and a point of it. -/
abbrev ofPt (X : KTop.{u}) (x : X) : Obj.{u} :=
  Under.mk (mk (A := Pt) (B := X) (fun _ ↦ x) continuous_const)

/-- The point `z` of `k(A × B)` lies in the wedge `A × {b₀} ∪ {a₀} × B`. -/
def InW (A B : Obj.{u}) (z : Pr A.right B.right) : Prop :=
  (fromP z).1 = base A ∨ (fromP z).2 = base B

/-- The relation collapsing the wedge. -/
def wedgeRel (A B : Obj.{u}) (x y : Pr A.right B.right) : Prop := InW A B x ∧ InW A B y

/-- The space of `A ∧ B`: `k(A × B)` with the wedge collapsed. -/
abbrev smashK (A B : Obj.{u}) : KTop.{u} := GeneratedByTopCat.of (Quot (wedgeRel A B))

/-- The point `[a, b]` of `A ∧ B`. -/
abbrev smk {A B : Obj.{u}} (a : A.right) (b : B.right) : smashK A B := Quot.mk _ (ofP a b)

/-- The smash product `A ∧ B`, based at the class of the wedge. -/
abbrev smash (A B : Obj.{u}) : Obj.{u} := ofPt (smashK A B) (smk (base A) (base B))

/-- The unit `S⁰`: the two-point space `k(OnePoint ∗)`, based at `∞`. -/
abbrev S0 : Obj.{u} := ofPt (kify (OnePoint PUnit.{u + 1})) (toK ∞)

/-- The point of `S⁰` other than the basepoint. -/
abbrev s0one : (S0.{u}).right := toK ((PUnit.unit : PUnit.{u + 1}) : OnePoint PUnit.{u + 1})

/-- A case split on `S⁰` with equal branches is constant. -/
theorem elim_same {X : Type u} (x : X) (p : OnePoint PUnit.{u + 1}) :
    (p.elim x fun _ ↦ x) = x := by
  cases p <;> rfl

/-- A function out of `A ∧ B` from one of two variables that sends the wedge to `x₀`. -/
def smashLift {A B : Obj.{u}} {X : Type u} (f : A.right → B.right → X) (x₀ : X)
    (hl : ∀ b, f (base A) b = x₀) (hr : ∀ a, f a (base B) = x₀) : smashK A B → X :=
  Quot.lift (fun z ↦ f (fromP z).1 (fromP z).2) fun x y h ↦ by
    have key : ∀ z, InW A B z → f (fromP z).1 (fromP z).2 = x₀ := fun z hz ↦ by
      rcases hz with hz | hz
      · exact (congrArg (fun a ↦ f a _) hz).trans (hl _)
      · exact (congrArg (f _) hz).trans (hr _)
    exact (key x h.1).trans (key y h.2).symm

/-- Every point of `A ∧ B` is some `[a, b]`. -/
@[elab_as_elim]
theorem smash_ind {A B : Obj.{u}} {motive : smashK A B → Prop}
    (h : ∀ a b, motive (smk a b)) (q : smashK A B) : motive q :=
  Quot.ind (fun z ↦ h (fromP z).1 (fromP z).2) q

/-- `smashLift` computes on `[a, b]`. -/
theorem smashLift_mk {A B : Obj.{u}} {X : Type u} (f : A.right → B.right → X) (x₀ : X)
    (hl : ∀ b, f (base A) b = x₀) (hr : ∀ a, f a (base B) = x₀) (a : A.right) (b : B.right) :
    smashLift f x₀ hl hr (smk a b) = f a b := rfl

/-- `[a, b]` is the basepoint once `a` is. -/
theorem smk_base_left {A B : Obj.{u}} (b : B.right) : smk (base A) b = base (smash A B) :=
  Quot.sound ⟨Or.inl rfl, Or.inl rfl⟩

/-- `[a, b]` is the basepoint once `b` is. -/
theorem smk_base_right {A B : Obj.{u}} (a : A.right) : smk a (base B) = base (smash A B) :=
  Quot.sound ⟨Or.inr rfl, Or.inl rfl⟩

/-- The underlying function of a based map sends the basepoint to the basepoint. -/
theorem ap_base {A A' : Obj.{u}} (f : A ⟶ A') : ap f.right (base A) = base A' :=
  congrArg (fun k ↦ ap k PUnit.unit) (Under.w f)

/-- `f ∧ g` on points: `[a, b] ↦ [f a, g b]`. -/
def smashMapFun {A A' B B' : Obj.{u}} (f : A ⟶ A') (g : B ⟶ B') :
    smashK A B → smashK A' B' :=
  smashLift (fun a b ↦ smk (ap f.right a) (ap g.right b)) (base (smash A' B'))
    (fun b ↦ by rw [ap_base]; exact smk_base_left _)
    (fun a ↦ by rw [ap_base]; exact smk_base_right _)

/-- `α` on points: `[[a, b], c] ↦ [a, [b, c]]`. -/
def assocFun (A B C : Obj.{u}) : smashK (smash A B) C → smashK A (smash B C) :=
  smashLift (fun q c ↦ smashLift (fun a b ↦ smk a (smk b c)) (base (smash A (smash B C)))
      (fun _ ↦ smk_base_left _)
      (fun a ↦ (congrArg (smk a) (smk_base_left c)).trans (smk_base_right a)) q)
    (base (smash A (smash B C))) (fun _ ↦ smk_base_left _)
    (fun q ↦ by
      induction q using Quot.ind with
      | mk z => exact (congrArg (smk _) (smk_base_right _)).trans (smk_base_right _))

/-- `α⁻¹` on points: `[a, [b, c]] ↦ [[a, b], c]`. -/
def assocInvFun (A B C : Obj.{u}) : smashK A (smash B C) → smashK (smash A B) C :=
  smashLift (fun a q ↦ smashLift (fun b c ↦ smk (smk a b) c) (base (smash (smash A B) C))
      (fun c ↦ (congrArg (smk · c) (smk_base_right a)).trans (smk_base_left c))
      (fun _ ↦ smk_base_right _) q)
    (base (smash (smash A B) C))
    (fun q ↦ by
      induction q using Quot.ind with
      | mk z => exact (congrArg (smk · _) (smk_base_left _)).trans (smk_base_left _))
    (fun _ ↦ smk_base_right _)

/-- `λ` on points: `[1, a] ↦ a`, `[∞, a] ↦ a₀`. -/
def lunitFun (A : Obj.{u}) : smashK S0 A → A.right :=
  smashLift (fun s a ↦ (fromK s).elim (base A) fun _ ↦ a) (base A) (fun _ ↦ rfl)
    (fun s ↦ elim_same _ (fromK s))

/-- `λ⁻¹` on points: `a ↦ [1, a]`. -/
def lunitInvFun (A : Obj.{u}) : A.right → smashK S0 A := fun a ↦ smk s0one a

/-- `ρ` on points: `[a, 1] ↦ a`, `[a, ∞] ↦ a₀`. -/
def runitFun (A : Obj.{u}) : smashK A S0 → A.right :=
  smashLift (fun a s ↦ (fromK s).elim (base A) fun _ ↦ a) (base A)
    (fun s ↦ elim_same _ (fromK s)) (fun _ ↦ rfl)

/-- `ρ⁻¹` on points: `a ↦ [a, 1]`. -/
def runitInvFun (A : Obj.{u}) : A.right → smashK A S0 := fun a ↦ smk a s0one

/-- `β` on points: `[a, b] ↦ [b, a]`. -/
def braidFun (A B : Obj.{u}) : smashK A B → smashK B A :=
  smashLift (fun a b ↦ smk b a) (base (smash B A)) (fun _ ↦ smk_base_right _)
    (fun _ ↦ smk_base_left _)

/-- `f ∧ g` is continuous. -/
theorem smashMapFun_continuous {A A' B B' : Obj.{u}} (f : A ⟶ A') (g : B ⟶ B') :
    Continuous (smashMapFun f g) :=
  continuous_quot_lift _ (continuous_quot_mk.comp (f.right ⊗ₘ g.right).hom.hom.continuous)

/-- A based map from a continuous function that keeps the basepoint. -/
def bmk {A B : Obj.{u}} (f : A.right → B.right) (hf : Continuous f) (h : f (base A) = base B) :
    A ⟶ B :=
  Under.homMk (mk f hf) (ObjectProperty.hom_ext _ (TopCat.hom_ext (ContinuousMap.ext
    fun _ ↦ h)))

/-- The smash product `f ∧ g` of based maps. -/
def smashMap {A A' B B' : Obj.{u}} (f : A ⟶ A') (g : B ⟶ B') : smash A B ⟶ smash A' B' :=
  bmk (smashMapFun f g) (smashMapFun_continuous f g)
    (congrArg₂ smk (ap_base f) (ap_base g))

/-- Based maps out of `A ∧ B` agreeing on every `[a, b]` are equal. -/
theorem smash_hom_ext {A B C : Obj.{u}} {f g : smash A B ⟶ C}
    (h : ∀ a b, ap f.right (smk a b) = ap g.right (smk a b)) : f = g :=
  Under.UnderMorphism.ext (hom_ext' (smash_ind h))

/-- A based iso from two continuous mutually inverse functions. -/
def bIso {A B : Obj.{u}} (f : A.right → B.right) (g : B.right → A.right) (hf : Continuous f)
    (hg : Continuous g) (h : f (base A) = base B) (hfg : ∀ a, g (f a) = a)
    (hgf : ∀ b, f (g b) = b) : A ≅ B where
  hom := bmk f hf h
  inv := bmk g hg (((congrArg g h).symm).trans (hfg _))
  hom_inv_id := Under.UnderMorphism.ext (hom_ext' hfg)
  inv_hom_id := Under.UnderMorphism.ext (hom_ext' hgf)

/-- The k-product `A × -` preserves quotient maps: a map out of `A × (Y/r)` is continuous once
its composite with `A × Y → A × (Y/r)` is. -/
theorem tensorQuot (A Y Z : KTop.{u}) (r : Y → Y → Prop)
    (f : Pr A (GeneratedByTopCat.of (Quot r)) → Z)
    (hf : Continuous (fun x : Pr A Y ↦ f (ofP (fromP x).1 (Quot.mk r (fromP x).2)))) :
    Continuous f := by
  let φ : A ⊗ Y ⟶ Z := mk _ hf
  let g : Quot r → Map A Z := Quot.lift (fun y ↦ ap (curryK φ) y) fun y y' h ↦
    map_ext fun a ↦ by
      change f (ofP (fromP (ofP a y)).1 (Quot.mk r (fromP (ofP a y)).2)) =
        f (ofP (fromP (ofP a y')).1 (Quot.mk r (fromP (ofP a y')).2))
      exact congrArg (fun q ↦ f (ofP a q)) (Quot.sound h)
  let ψ : GeneratedByTopCat.of (Quot r) ⟶ Map A Z :=
    mk g (continuous_quot_lift _ (curryK φ).hom.hom.continuous)
  have key : ∀ z, ap (uncurryK ψ) z = f z := by
    intro z
    rw [uncurryK_apply]
    obtain ⟨⟨a, q⟩, rfl⟩ : ∃ p, toK (T := A × Quot r) p = z := ⟨fromP z, rfl⟩
    induction q using Quot.ind with
    | mk y => rfl
  have hfun : (fun z ↦ ap (uncurryK ψ) z) = f := funext key
  exact hfun ▸ (uncurryK ψ).hom.hom.continuous

/-- The based k-spaces whose space is weak Hausdorff. -/
def IsWH : ObjectProperty Obj.{u} := fun A ↦ WeakHausdorffSpace.{u} A.right

/-- Based weak Hausdorff k-spaces, as a full subcategory of the based k-spaces. -/
abbrev TObj : Type (u + 1) := IsWH.{u}.FullSubcategory

/-- `S⁰` is weak Hausdorff: a compact image in `k(OnePoint ∗)` is the preimage under the
continuous `fromK` of a compact, hence closed, set of the Hausdorff `OnePoint ∗`. -/
theorem isWH_S0 : IsWH S0.{u} := by
  refine ⟨fun K g ↦ ?_⟩
  have hc : Continuous fun k ↦ fromK (T := OnePoint PUnit.{u + 1}) (g k) :=
    (WithGeneratedByTopology.continuous_equiv (X := KTest.{u})
      (Y := OnePoint PUnit.{u + 1})).comp g.continuous
  have hr : Set.range g =
      fromK ⁻¹' Set.range fun k ↦ fromK (T := OnePoint PUnit.{u + 1}) (g k) := by
    ext x
    exact ⟨fun ⟨k, hk⟩ ↦ ⟨k, congrArg (fromK (T := OnePoint PUnit.{u + 1})) hk⟩,
      fun ⟨k, hk⟩ ↦ ⟨k, (WithGeneratedByTopology.equiv (X := KTest.{u})
        (Y := OnePoint PUnit.{u + 1})).injective hk⟩⟩
  rw [hr]
  exact (isCompact_range hc).isClosed.preimage WithGeneratedByTopology.continuous_equiv

/-- The based mapping carrier `{v ∈ Map(A, C) | v(a₀) = c₀}`, k-ified. -/
abbrev FStarK (A C : Obj.{u}) : KTop.{u} :=
  kify {v : Map A.right C.right // fn v (base A) = base C}

/-- The based mapping space `F_*(A, C)`, based at the constant map at `c₀`. -/
abbrev FStar (A C : Obj.{u}) : Obj.{u} :=
  ofPt (FStarK A C) (toK ⟨toM ⟨fun _ ↦ base C, continuous_const.continuousGeneratedBy⟩, rfl⟩)

def pCurryFun {A B C : Obj.{u}} (φ : smash A B ⟶ C) (b : B.right) : FStarK A C :=
  toK ⟨toM ⟨fun a ↦ ap φ.right (smk a b), (φ.right.hom.hom.continuous.comp
    (continuous_quot_mk.comp (plift (𝟙 _) (mk (fun _ ↦ b) continuous_const)).hom.hom.continuous)
      ).continuousGeneratedBy⟩, (congrArg (ap φ.right) (smk_base_left b)).trans (ap_base φ)⟩

def pUncurryFun {A B C : Obj.{u}} (ψ : B ⟶ FStar A C) : smashK A B → C.right :=
  smashLift (fun a b ↦ fn (fromK (ap ψ.right b)).1 a) (base C) (fun b ↦ (fromK (ap ψ.right b)).2)
    (fun a ↦ by rw [ap_base]; rfl)

/-- Currying and uncurrying of based maps are continuous. -/
def PointedExpLaw : Prop :=
  (∀ {A B C : Obj.{u}} (φ : smash A B ⟶ C), Continuous (pCurryFun φ)) ∧
  (∀ {A B C : Obj.{u}} (ψ : B ⟶ FStar A C), Continuous (pUncurryFun ψ))

/-- `b ↦ (a ↦ φ [a, b])` is continuous. -/
theorem PointedExpLaw.curry (h : PointedExpLaw.{u}) :
    ∀ {A B C : Obj.{u}} (φ : smash A B ⟶ C), Continuous (pCurryFun φ) :=
  h.1

/-- `[a, b] ↦ ψ b a` is continuous. -/
theorem PointedExpLaw.uncurry (h : PointedExpLaw.{u}) :
    ∀ {A B C : Obj.{u}} (ψ : B ⟶ FStar A C), Continuous (pUncurryFun ψ) :=
  h.2

/-- `pCurryFun φ` keeps the basepoint: `a ↦ φ [a, b₀]` is the constant map at `c₀`. -/
theorem pr_ext_fstar {A B C : Obj.{u}} (φ : smash A B ⟶ C) :
    pCurryFun φ (base B) = base (FStar A C) :=
  (WithGeneratedByTopology.equiv (X := KTest.{u})).injective (Subtype.ext (map_ext fun a ↦
    (congrArg (ap φ.right) (smk_base_right a)).trans (ap_base φ)))

/-- The pointed exponential law `(A ∧ B ⟶ C) ≃ (B ⟶ F_*(A, C))`, from `PointedExpLaw`; its
inverse laws hold on points (`Quot.ind`, `map_ext`). -/
def pHomEquiv (h : PointedExpLaw.{u}) (A B C : Obj.{u}) : (smash A B ⟶ C) ≃ (B ⟶ FStar A C) where
  toFun φ := bmk (pCurryFun φ) (h.curry φ) (pr_ext_fstar φ)
  invFun ψ := bmk (pUncurryFun ψ) (h.uncurry ψ) ((fromK (ap ψ.right (base B))).2)
  left_inv φ := Under.UnderMorphism.ext (hom_ext' fun q ↦ by
    induction q using Quot.ind with
    | mk z => rfl)
  right_inv ψ := Under.UnderMorphism.ext (hom_ext' fun b ↦ by
    refine (WithGeneratedByTopology.equiv (X := KTest.{u})).injective (Subtype.ext ?_)
    exact map_ext fun a ↦ rfl)

/-- `pHomEquiv` applied: `b ↦ (a ↦ φ [a, b])`. -/
theorem pHomEquiv_apply (h : PointedExpLaw.{u}) {A B C : Obj.{u}} (φ : smash A B ⟶ C)
    (b : B.right) : ap (pHomEquiv h A B C φ).right b = pCurryFun φ b := rfl

/-- `pHomEquiv` inverted: `[a, b] ↦ ψ b a`. -/
theorem pHomEquiv_symm_apply (h : PointedExpLaw.{u}) {A B C : Obj.{u}} (ψ : B ⟶ FStar A C)
    (a : A.right) (b : B.right) :
    ap ((pHomEquiv h A B C).symm ψ).right (smk a b) = fn (fromK (ap ψ.right b)).1 a := rfl

/-- `pHomEquiv` is natural in `B`. -/
theorem pHomEquiv_naturality (h : PointedExpLaw.{u}) {A B' B C : Obj.{u}} (f : B' ⟶ B)
    (φ : smash A B ⟶ C) :
    pHomEquiv h A B' C (smashMap (𝟙 A) f ≫ φ) = f ≫ pHomEquiv h A B C φ :=
  Under.UnderMorphism.ext (hom_ext' fun _ ↦
    (WithGeneratedByTopology.equiv (X := KTest.{u})).injective (Subtype.ext (map_ext fun _ ↦ rfl)))

end KTopStar
