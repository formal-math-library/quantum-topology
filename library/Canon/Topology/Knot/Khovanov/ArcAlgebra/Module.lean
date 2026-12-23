import Canon.Topology.Knot.Khovanov.ArcAlgebra.Basic
import Canon.Topology.Knot.Khovanov.Cobordism.Corners
import Mathlib.Algebra.Homology.DerivedCategory.TStructure
import Mathlib.Algebra.Homology.Embedding.CochainComplex
import Mathlib.Algebra.Homology.HomotopyCategory
import Mathlib.Algebra.Module.Projective
import Mathlib.CategoryTheory.Abelian.Basic
import Mathlib.CategoryTheory.Preadditive.Projective.Basic

noncomputable section

open CategoryTheory Limits
open scoped TensorProduct DirectSum

namespace Khovanov

/-- Khovanov's ring `Hⁿ = ⊕_{a,b ∈ Bⁿ} _b(Hⁿ)_a`, `_b(Hⁿ)_a = F(W(b)a){n}`,
`A = ℤ[X]/(X²)`.
See more: Khovanov, A functor-valued invariant of tangles, §2.4, equations (12)-(17).
Catalogue: qt-con-khovanov-s-arc-algebra. -/
abbrev ArcRing (n : ℕ) : Type := ArcAlgebra ℤ (DualNumber ℤ) n

open scoped Classical in
/-- The grading of `Hⁿ`: degree `j` of `F(W(b)a){n}` is degree `j - n` of `A^{⊗k}` for
`deg 1 = -1`, `deg X = 1`, i.e. degree `n - j` of `tensorGrading` (`deg 1 = 1`).
See more: Khovanov, A functor-valued invariant of tangles, §2.4, equations (12)-(17).
Catalogue: qt-con-khovanov-s-arc-algebra. -/
def arcRingGrading (n : ℕ) (j : ℤ) : Submodule ℤ (ArcRing n) :=
  ⨆ p : CrossinglessMatching n × CrossinglessMatching n,
    (tensorGrading ℤ (Quotient (p.2.circles p.1)) ((n : ℤ) - j)).map
      (ArcAlgebra.single ℤ (DualNumber ℤ) p.1 p.2)

/-- An object of `Hⁿ-mod`: a finitely generated graded left `Hⁿ`-module.
See more: Khovanov, A functor-valued invariant of tangles, §2.5, unnumbered.
Catalogue: qt-con-the-category-h-n-mod. -/
structure ArcModule (n : ℕ) where
  /-- The underlying abelian group. -/
  carrier : Type
  [addCommGroup : AddCommGroup carrier]
  /-- The degree-`j` part. -/
  grading : ℤ → Submodule ℤ carrier
  isInternal : DirectSum.IsInternal grading
  /-- The action of `Hⁿ`. -/
  act : ArcRing n →ₗ[ℤ] carrier →ₗ[ℤ] carrier
  act_mul : ∀ x y v, act (ArcAlgebra.mul (comul ℤ) x y) v = act x (act y v)
  act_one : ∀ v, act (ArcAlgebra.one ℤ (DualNumber ℤ) n) v = v
  act_mem : ∀ i j x v, x ∈ arcRingGrading n i → v ∈ grading j →
    act x v ∈ grading (i + j)
  finite : Module.Finite ℤ carrier

attribute [instance] ArcModule.addCommGroup

namespace ArcModule

variable {n : ℕ}

/-- The morphisms of `Hⁿ-mod`: the grading-preserving `Hⁿ`-linear maps.
See more: Khovanov, A functor-valued invariant of tangles, §2.5, unnumbered.
Catalogue: qt-con-the-category-h-n-mod. -/
def homSubgroup (M N : ArcModule n) : AddSubgroup (M.carrier →ₗ[ℤ] N.carrier) where
  carrier := {f | (∀ x v, f (M.act x v) = N.act x (f v)) ∧
    ∀ j, ∀ v ∈ M.grading j, f v ∈ N.grading j}
  add_mem' hf hg := ⟨fun x v => by simp only [LinearMap.add_apply, hf.1, hg.1, map_add],
    fun j v hv => add_mem (hf.2 j v hv) (hg.2 j v hv)⟩
  zero_mem' := ⟨fun x v => by simp only [LinearMap.zero_apply, map_zero],
    fun _ _ _ => zero_mem _⟩
  neg_mem' hf := ⟨fun x v => by simp only [LinearMap.neg_apply, hf.1, map_neg],
    fun j v hv => neg_mem (hf.2 j v hv)⟩

/-- The category `Hⁿ-mod`.
See more: Khovanov, A functor-valued invariant of tangles, §2.5, unnumbered.
Catalogue: qt-con-the-category-h-n-mod. -/
instance : Category (ArcModule n) where
  Hom M N := homSubgroup M N
  id _ := ⟨LinearMap.id, fun _ _ => rfl, fun _ _ hv => hv⟩
  comp f g := ⟨g.1 ∘ₗ f.1, fun x v => by simp only [LinearMap.comp_apply, f.2.1, g.2.1],
    fun j v hv => g.2.2 j _ (f.2.2 j v hv)⟩
  id_comp _ := Subtype.ext (LinearMap.ext fun _ => rfl)
  comp_id _ := Subtype.ext (LinearMap.ext fun _ => rfl)
  assoc _ _ _ := Subtype.ext (LinearMap.ext fun _ => rfl)

/-- `Hⁿ-mod` is preadditive: morphisms are added pointwise.
See more: Khovanov, A functor-valued invariant of tangles, §2.5, unnumbered.
Catalogue: qt-con-the-category-h-n-mod. -/
instance : Preadditive (ArcModule n) where
  homGroup M N := inferInstanceAs (AddCommGroup (homSubgroup M N))
  add_comp _ _ _ f f' g := Subtype.ext (LinearMap.ext fun v => map_add g.1 (f.1 v) (f'.1 v))
  comp_add _ _ _ _ _ _ := Subtype.ext (LinearMap.ext fun _ => rfl)

/-- The grading shift `{k}` on `Hⁿ-mod`: `M{k}` is `M` with degree-`j` part `M_{j-k}`, so every
degree moves up by `k`; a morphism is sent to the same map.
See more: Khovanov, A functor-valued invariant of tangles, §2.5, unnumbered.
Catalogue: qt-con-the-category-h-n-mod. -/
def shift (k : ℤ) : ArcModule n ⥤ ArcModule n where
  obj M :=
    { carrier := M.carrier
      grading := fun j => M.grading (j - k)
      isInternal := by
        have h := (DirectSum.isInternal_submodule_iff_iSupIndep_and_iSup_eq_top _).1 M.isInternal
        refine (DirectSum.isInternal_submodule_iff_iSupIndep_and_iSup_eq_top _).2
          ⟨h.1.comp (Equiv.subRight k).injective, ?_⟩
        rw [← h.2]
        exact (Equiv.subRight k).iSup_comp (g := M.grading)
      act := M.act
      act_mul := M.act_mul
      act_one := M.act_one
      act_mem := fun i j x v hx hv => by
        have h := M.act_mem i (j - k) x v hx hv
        rwa [← add_sub_assoc] at h
      finite := M.finite }
  map f := ⟨f.1, f.2.1, fun j v hv => f.2.2 (j - k) v hv⟩
  map_id _ := Subtype.ext (LinearMap.ext fun _ => rfl)
  map_comp _ _ := Subtype.ext (LinearMap.ext fun _ => rfl)

end ArcModule

/-- `HPⁿ-mod`: the full subcategory of projective objects of `Hⁿ-mod`.
See more: Khovanov, A functor-valued invariant of tangles, §2.5, unnumbered.
Catalogue: qt-con-the-subcategory-hpn-mod-of-projective-h-n-modules. -/
abbrev ProjArcModule (n : ℕ) : Type 1 :=
  ObjectProperty.FullSubcategory fun M : ArcModule n => Projective M

/-- `Pₐ = ⊕_{b ∈ Bⁿ} _b(Hⁿ)_a`, as a `ℤ`-submodule of `Hⁿ`.
See more: Khovanov, A functor-valued invariant of tangles, §2.5, unnumbered.
Catalogue: qt-con-the-indecomposable-projective-h-n-module-p-a. -/
def leftProjective {n : ℕ} (a : CrossinglessMatching n) : Submodule ℤ (ArcRing n) :=
  ⨆ b, LinearMap.range (ArcAlgebra.single ℤ (DualNumber ℤ) b a)

/-- `ₐP = ⊕_{b ∈ Bⁿ} _a(Hⁿ)_b`, as a `ℤ`-submodule of `Hⁿ`.
See more: Khovanov, A functor-valued invariant of tangles, §2.5, unnumbered.
Catalogue: qt-con-the-indecomposable-right-projective-h-n-module-ap. -/
def rightProjective {n : ℕ} (a : CrossinglessMatching n) : Submodule ℤ (ArcRing n) :=
  ⨆ b, LinearMap.range (ArcAlgebra.single ℤ (DualNumber ℤ) a b)

/-- `Kⁿ = K(Hⁿ-mod)`: bounded complexes of `Hⁿ-mod` up to homotopy.
See more: Khovanov, A functor-valued invariant of tangles, p. 21, prose, unnumbered.
Catalogue: qt-not-the-categories-kpn-and-kn. -/
abbrev ArcHomotopyCategory (n : ℕ) : Type 1 := ObjectProperty.FullSubcategory
  fun K : HomotopyCategory (ArcModule n) (.up ℤ) =>
    ∃ a b, CochainComplex.IsStrictlyGE K.as a ∧ CochainComplex.IsStrictlyLE K.as b

/-- `KPⁿ = K(HPⁿ-mod)`: bounded complexes of `HPⁿ-mod` up to homotopy.
See more: Khovanov, A functor-valued invariant of tangles, p. 21, prose, unnumbered.
Catalogue: qt-not-the-categories-kpn-and-kn. -/
abbrev ProjArcHomotopyCategory (n : ℕ) : Type 1 := ObjectProperty.FullSubcategory
  fun K : HomotopyCategory (ProjArcModule n) (.up ℤ) =>
    ∃ a b, CochainComplex.IsStrictlyGE K.as a ∧ CochainComplex.IsStrictlyLE K.as b

/-- `Dⁿ = D^b(Hⁿ-mod)`, for `Hⁿ-mod` abelian (kernels, cokernels, coimage ≅ image).
See more: Khovanov, A functor-valued invariant of tangles, §5.3, unnumbered.
Catalogue: qt-not-notation-d-n-for-the-bounded-derived-category-of-h-n-mod. -/
abbrev ArcDerivedCategory (n : ℕ) [HasKernels (ArcModule n)] [HasCokernels (ArcModule n)]
    [HasFiniteProducts (ArcModule n)]
    [∀ {X Y : ArcModule n} (f : X ⟶ Y), IsIso (Abelian.coimageImageComparison f)] :=
  letI := Abelian.ofCoimageImageComparisonIsIso (C := ArcModule n)
  letI := HasDerivedCategory.standard (ArcModule n)
  DerivedCategory.Bounded (ArcModule n)

/-- An `(m, n)`-bimodule: a graded `(Hᵐ, Hⁿ)`-bimodule.
See more: Khovanov, A functor-valued invariant of tangles, §2.6.a, unnumbered.
Catalogue: qt-not-m-n-bimodule-shorthand. -/
structure ArcBimodule (m n : ℕ) where
  /-- The underlying abelian group. -/
  carrier : Type
  [addCommGroup : AddCommGroup carrier]
  /-- The degree-`j` part. -/
  grading : ℤ → Submodule ℤ carrier
  isInternal : DirectSum.IsInternal grading
  /-- The left action of `Hᵐ`. -/
  actLeft : ArcRing m →ₗ[ℤ] carrier →ₗ[ℤ] carrier
  /-- The right action of `Hⁿ`. -/
  actRight : carrier →ₗ[ℤ] ArcRing n →ₗ[ℤ] carrier
  actLeft_mul : ∀ x y v, actLeft (ArcAlgebra.mul (comul ℤ) x y) v = actLeft x (actLeft y v)
  actLeft_one : ∀ v, actLeft (ArcAlgebra.one ℤ (DualNumber ℤ) m) v = v
  actRight_mul : ∀ v x y,
    actRight v (ArcAlgebra.mul (comul ℤ) x y) = actRight (actRight v x) y
  actRight_one : ∀ v, actRight v (ArcAlgebra.one ℤ (DualNumber ℤ) n) = v
  act_comm : ∀ x v y, actLeft x (actRight v y) = actRight (actLeft x v) y
  actLeft_mem : ∀ i j x v, x ∈ arcRingGrading m i → v ∈ grading j →
    actLeft x v ∈ grading (i + j)
  actRight_mem : ∀ i j v y, v ∈ grading i → y ∈ arcRingGrading n j →
    actRight v y ∈ grading (i + j)

attribute [instance] ArcBimodule.addCommGroup

open scoped Classical in
/-- `F_A` of a surface from circles `ι₁ ⊔ ι₂` to circles `κ` with components `Γ` (`in₁`,
`in₂`, `out` give each circle's component), `s γ` saddles and a base output circle `base γ` on
each: merge onto the base circles, multiply by `m(Δ 1)` per genus `(2 + s - #circles)/2`,
comultiply onto `κ`.
See more: Khovanov, A functor-valued invariant of tangles, §2.7, p. 21, unnumbered, formula (20).
Catalogue: qt-def-the-bimodule-f-a-associated-to-a-plane-diagram. -/
def surfaceMul {ι₁ ι₂ κ Γ : Type*} [Fintype ι₁] [Fintype ι₂] [Fintype κ]
    (in₁ : ι₁ → Γ) (in₂ : ι₂ → Γ) (out : κ → Γ) (base : Γ → κ)
    (s : Γ → ℕ) :
    (⨂[ℤ] _ : ι₁, DualNumber ℤ) →ₗ[ℤ]
      (⨂[ℤ] _ : ι₂, DualNumber ℤ) →ₗ[ℤ] ⨂[ℤ] _ : κ, DualNumber ℤ :=
  ((LinearMap.mul ℤ _).compl₁₂ (mulAlong ℤ (base ∘ in₁))
      (mulAlong ℤ (base ∘ in₂))).compr₂
    (LinearMap.mulRight ℤ (∏ o, if base (out o) = o then
      PiTensorProduct.singleAlgHom (R := ℤ) (A := fun _ : κ => DualNumber ℤ) o
        (LinearMap.mul' ℤ _ (comul ℤ 1) ^ ((2 + s (out o) - (Nat.card {i // in₁ i = out o} +
          Nat.card {i // in₂ i = out o} + Nat.card {k // out k = out o})) / 2))
    else Algebra.TensorProduct.productMap
      (PiTensorProduct.singleAlgHom (R := ℤ) (A := fun _ : κ => DualNumber ℤ)
        (base (out o)))
      (PiTensorProduct.singleAlgHom (R := ℤ) (A := fun _ : κ => DualNumber ℤ) o)
      (comul ℤ 1)))

variable {m n : ℕ}

/-- The marked points of a flat `(m, n)`-tangle: `inl k` is `(k + 1, 1)`,
`inr k` is `(k + 1, 0)`.
See more: Khovanov, A functor-valued invariant of tangles, §2.7, p. 21, unnumbered, formula (20).
Catalogue: qt-def-the-bimodule-f-a-associated-to-a-plane-diagram. -/
def _root_.FlatTangle.endpoint : Fin (2 * m) ⊕ Fin (2 * n) → ℝ × ℝ
  | .inl k => (((k : ℕ) : ℝ) + 1, 1)
  | .inr k => (((k : ℕ) : ℝ) + 1, 0)

/-- The number of closed circles of `a`: the components of `a` not meeting `ℝ × {0, 1}`.
See more: Khovanov, A functor-valued invariant of tangles, §2.7, p. 21, unnumbered, formula (20).
Catalogue: qt-def-the-bimodule-f-a-associated-to-a-plane-diagram. -/
def _root_.FlatTangle.numCircles (a : FlatTangle m n) : ℕ :=
  Nat.card (ConnectedComponents ↥(a.carrier \ FlatTangle.discardCircles a.carrier))

/-- Marked points joined by an arc of `t` or `t'` (top), of `b` or `b'` (bottom), or within `a`:
for `t = t'`, `b = b'` the arc-circles of `W(t)ab`, else the components of `Id S Id` on it.
See more: Khovanov, A functor-valued invariant of tangles, §2.7, p. 21, unnumbered, formula (20).
Catalogue: qt-def-the-bimodule-f-a-associated-to-a-plane-diagram. -/
def closureSetoid (t t' : CrossinglessMatching m) (a : FlatTangle m n)
    (b b' : CrossinglessMatching n) : Setoid (Fin (2 * m) ⊕ Fin (2 * n)) :=
  Relation.EqvGen.setoid fun x y =>
    (∃ i, x = .inl i ∧ (y = .inl (t.pair i) ∨ y = .inl (t'.pair i))) ∨
    (∃ i, x = .inr i ∧ (y = .inr (b.pair i) ∨ y = .inr (b'.pair i))) ∨
    FlatTangle.endpoint y ∈ connectedComponentIn a.carrier (FlatTangle.endpoint x)

/-- `F(a) = ⊕_{c ∈ Bᵐ, b ∈ Bⁿ} F(W(c)ab){n}`, one factor `A` per circle of `W(c)ab`.
See more: Khovanov, A functor-valued invariant of tangles, §2.7, p. 21, unnumbered, formula (20).
Catalogue: qt-def-the-bimodule-f-a-associated-to-a-plane-diagram. -/
abbrev DiagramBimodule (a : FlatTangle m n) : Type :=
  ⨁ p : CrossinglessMatching m × CrossinglessMatching n,
    ⨂[ℤ] _ : Quotient (closureSetoid p.1 p.1 a p.2 p.2) ⊕ Fin a.numCircles, DualNumber ℤ

namespace DiagramBimodule

/-- The summand `_cF(a)_b = F(W(c)ab){n}`.
See more: Khovanov, A functor-valued invariant of tangles, §2.7, p. 21, unnumbered, formula (20).
Catalogue: qt-def-the-bimodule-f-a-associated-to-a-plane-diagram. -/
abbrev Summand (a : FlatTangle m n) (c : CrossinglessMatching m) (b : CrossinglessMatching n) :=
  ⨂[ℤ] _ : Quotient (closureSetoid c c a b b) ⊕ Fin a.numCircles, DualNumber ℤ

open scoped Classical in
/-- The grading of `F(a)`: degree `j` of `F(W(c)ab){n}` is degree `n - j` of `tensorGrading`.
See more: Khovanov, A functor-valued invariant of tangles, §2.7, p. 21, unnumbered, formula (20).
Catalogue: qt-def-the-bimodule-f-a-associated-to-a-plane-diagram. -/
def grading (a : FlatTangle m n) (j : ℤ) : Submodule ℤ (DiagramBimodule a) :=
  ⨆ p, (tensorGrading ℤ _ ((n : ℤ) - j)).map
    (DirectSum.lof ℤ _ (fun p : CrossinglessMatching m × CrossinglessMatching n =>
      Summand a p.1 p.2) p)

open scoped Classical in
/-- `_d(Hᵐ)_c ⊗ _{c'}F(a)_b → _dF(a)_b` (used at `c' = c`):
`F_A` of `Id_{W(d)} S(c) Id_{ab}`.
See more: Khovanov, A functor-valued invariant of tangles, §2.7, p. 21, unnumbered, formula (20).
Catalogue: qt-def-the-bimodule-f-a-associated-to-a-plane-diagram. -/
def leftSummand (a : FlatTangle m n) (d c c' : CrossinglessMatching m)
    (b : CrossinglessMatching n) :
    ArcAlgebra.Summand ℤ (DualNumber ℤ) d c →ₗ[ℤ] Summand a c' b →ₗ[ℤ]
      Summand a d b :=
  surfaceMul (fun q => .inl (Quotient.mk (closureSetoid d c a b b) (.inl q.out)))
    (Sum.map (fun q => Quotient.mk (closureSetoid d c a b b) q.out) id)
    (Sum.map (fun q => Quotient.mk (closureSetoid d c a b b) q.out) id)
    (Sum.map (fun K => Quotient.mk (closureSetoid d d a b b) K.out) id)
    (Sum.elim (fun K => Nat.card {i // Quotient.mk _ (Sum.inl i) = K} / 2) fun _ => 0)

open scoped Classical in
/-- `_dF(a)_c ⊗ _{c'}(Hⁿ)_b → _dF(a)_b` (used at `c' = c`): `F_A` of `Id_{W(d)a} S(c) Id_b`.
See more: Khovanov, A functor-valued invariant of tangles, §2.7, p. 21, unnumbered, formula (20).
Catalogue: qt-def-the-bimodule-f-a-associated-to-a-plane-diagram. -/
def rightSummand (a : FlatTangle m n) (d : CrossinglessMatching m)
    (c c' b : CrossinglessMatching n) :
    Summand a d c →ₗ[ℤ] ArcAlgebra.Summand ℤ (DualNumber ℤ) c' b →ₗ[ℤ]
      Summand a d b :=
  surfaceMul (Sum.map (fun q => Quotient.mk (closureSetoid d d a c b) q.out) id)
    (fun q => .inl (Quotient.mk (closureSetoid d d a c b) (.inr q.out)))
    (Sum.map (fun q => Quotient.mk (closureSetoid d d a c b) q.out) id)
    (Sum.map (fun K => Quotient.mk (closureSetoid d d a b b) K.out) id)
    (Sum.elim (fun K => Nat.card {i // Quotient.mk _ (Sum.inr i) = K} / 2) fun _ => 0)

open scoped Classical in
/-- The left action of `Hᵐ` on `F(a)`; non-composable products vanish.
See more: Khovanov, A functor-valued invariant of tangles, §2.7, p. 21, unnumbered, formula (20).
Catalogue: qt-def-the-bimodule-f-a-associated-to-a-plane-diagram. -/
def actLeft (a : FlatTangle m n) :
    ArcRing m →ₗ[ℤ] DiagramBimodule a →ₗ[ℤ] DiagramBimodule a :=
  DirectSum.toModule ℤ _ _ fun p => LinearMap.flip <| DirectSum.toModule ℤ _ _ fun q =>
    if q.1 = p.2 then ((leftSummand a p.1 p.2 q.1 q.2).compr₂ (DirectSum.lof ℤ _
      (fun r : CrossinglessMatching m × CrossinglessMatching n => Summand a r.1 r.2)
        (p.1, q.2))).flip
    else 0

open scoped Classical in
/-- The right action of `Hⁿ` on `F(a)`; non-composable products vanish.
See more: Khovanov, A functor-valued invariant of tangles, §2.7, p. 21, unnumbered, formula (20).
Catalogue: qt-def-the-bimodule-f-a-associated-to-a-plane-diagram. -/
def actRight (a : FlatTangle m n) :
    DiagramBimodule a →ₗ[ℤ] ArcRing n →ₗ[ℤ] DiagramBimodule a :=
  DirectSum.toModule ℤ _ _ fun p => LinearMap.flip <| DirectSum.toModule ℤ _ _ fun q =>
    if q.1 = p.2 then ((rightSummand a p.1 p.2 q.1 q.2).compr₂ (DirectSum.lof ℤ _
      (fun r : CrossinglessMatching m × CrossinglessMatching n => Summand a r.1 r.2)
        (p.1, q.2))).flip
    else 0

end DiagramBimodule

end Khovanov

/-- A `(C₁, C₂)`-bimodule `N` (a right `C₂`-module is a left `C₂ᵐᵒᵖ`-module) is sweet:
finitely generated and projective as a left `C₁`-module and as a right `C₂`-module.
See more: Khovanov, A functor-valued invariant of tangles, Definition 1.
Catalogue: qt-def-sweet-bimodule. -/
structure IsSweetBimodule (C₁ C₂ N : Type*) [Ring C₁] [Ring C₂] [AddCommGroup N]
    [Module C₁ N] [Module C₂ᵐᵒᵖ N] [SMulCommClass C₁ C₂ᵐᵒᵖ N] : Prop where
  finite_left : Module.Finite C₁ N
  projective_left : Module.Projective C₁ N
  finite_right : Module.Finite C₂ᵐᵒᵖ N
  projective_right : Module.Projective C₂ᵐᵒᵖ N
