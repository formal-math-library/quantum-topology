/-
Unions of pieces moved by the exchange and the regrouping of the summands.
-/
import Canon.Lemmas.ShortProofs.TuraevViro.Pieces.BandStagesUnion
import Canon.Lemmas.ShortProofs.TuraevViro.Pieces.RelabelDiscsTrans
import Canon.TuraevViro.ExtendedTheory.Proofs.Pieces.UnionAssoc
import Canon.TuraevViro.ExtendedTheory.Proofs.Pieces.UnionRelabel

/-!
# Unions in another order or grouping

The union of two pieces moves along the exchange of the summands to the union in the other
order, and that of three along the regrouping to the other grouping, the union of vectors going
to the union of vectors.

## Main results

* `ShortProofs.TuraevViroExtended.Pieces.Piece.IsUnion.exists_comm_moveVector`: the exchange.
* `Piece.IsUnion.exists_assoc_moveVector`: the regrouping.
-/

universe w v u

open Set Function CategoryTheory MonoidalCategory TensorCat BordismB DefectTQFT TuraevViro
open PreAbstractSimplicialComplex StringNet
open scoped TensorProduct Manifold ContDiff

noncomputable section

namespace ShortProofs.TuraevViro

variable {X X₁ X₂ Z : Type*} [TopologicalSpace X] [TopologicalSpace X₁] [TopologicalSpace X₂]
  [TopologicalSpace Z] {T : TriangulationB X} {T₁ : TriangulationB X₁} {T₂ : TriangulationB X₂}
  {e : X₁ ⊕ X₂ ≃ₜ X} {i₁ : Fin T₁.numVertices → Fin T.numVertices}
  {i₂ : Fin T₂.numVertices → Fin T.numVertices}

/-- A renumbering which carries the parts of one union to those of another carries faces to
faces. -/
theorem IsSumTriangulation.image_mem_iff_of_comp {Y : Type*} [TopologicalSpace Y]
    {T' : TriangulationB Y} {i₁' : Fin T₁.numVertices → Fin T'.numVertices}
    {i₂' : Fin T₂.numVertices → Fin T'.numVertices} (h : IsSumTriangulation T T₁ T₂ e i₁ i₂)
    (σ : Fin T.numVertices ≃ Fin T'.numVertices)
    (h' : ∀ s, s ∈ T'.faces ↔
      (∃ t ∈ T₁.faces, t.image i₁' = s) ∨ ∃ t ∈ T₂.faces, t.image i₂' = s)
    (h₁ : σ ∘ i₁ = i₁') (h₂ : σ ∘ i₂ = i₂') (s : Finset (Fin T.numVertices)) :
    s.image σ ∈ T'.faces ↔ s ∈ T.faces := by
  classical
  rw [h', h.faces_iff, ← h₁, ← h₂]
  simp only [← Finset.image_image, (Finset.image_injective σ.injective).eq_iff]

/-- A renumbering which carries the vertices of the parts in their order keeps the direction of
every dart of a union. -/
theorem IsSumTriangulation.lt_iff_of_comp (h : IsSumTriangulation T T₁ T₂ e i₁ i₂) {n : ℕ}
    {σ : Fin T.numVertices → Fin n} (h₁ : StrictMono (σ ∘ i₁)) (h₂ : StrictMono (σ ∘ i₂))
    {a b : Fin T.numVertices} (hab : {a, b} ∈ T.faces) : a < b ↔ σ a < σ b := by
  classical
  rcases (h.faces_iff _).1 hab with ⟨t, -, ht⟩ | ⟨t, -, ht⟩
  · obtain ⟨x, -, rfl⟩ := Finset.mem_image.1 (ht ▸ Finset.mem_insert_self a {b})
    obtain ⟨y, -, rfl⟩ := Finset.mem_image.1
      (ht ▸ Finset.mem_insert_of_mem (Finset.mem_singleton_self b))
    exact h.strictMono_left.lt_iff_lt.trans h₁.lt_iff_lt.symm
  · obtain ⟨x, -, rfl⟩ := Finset.mem_image.1 (ht ▸ Finset.mem_insert_self a {b})
    obtain ⟨y, -, rfl⟩ := Finset.mem_image.1
      (ht ▸ Finset.mem_insert_of_mem (Finset.mem_singleton_self b))
    exact h.strictMono_right.lt_iff_lt.trans h₂.lt_iff_lt.symm

/-- The points of vertices with equal coordinates, from those of the images of points. -/
theorem point_of_map {Y : Type*} [TopologicalSpace Y] {T' : TriangulationB Y} {Φ : X → Y}
    (σ : Fin T.numVertices ≃ Fin T'.numVertices)
    (h : ∀ (x : stdSimplex ℝ (Fin T.numVertices))
      (hx : (x : Fin T.numVertices → ℝ) ∈ T.complex.stdRealization)
      (hy : (stdSimplex.map σ x : Fin T'.numVertices → ℝ) ∈ T'.complex.stdRealization),
      T'.toHomeomorph ⟨_, hy⟩ = Φ (T.toHomeomorph ⟨_, hx⟩))
    (z : T.complex.stdRealization) (z' : T'.complex.stdRealization)
    (hz : ∀ u, (z' : Fin T'.numVertices → ℝ) (σ u) = (z : Fin T.numVertices → ℝ) u) :
    T'.toHomeomorph z' = Φ (T.toHomeomorph z) := by
  obtain ⟨s, -, hs⟩ := mem_iUnion₂.1 z.2
  have e : (stdSimplex.map σ (⟨z.1, hs.1⟩ : stdSimplex ℝ (Fin T.numVertices)) :
      Fin T'.numVertices → ℝ) = z'.1 := funext fun a => by
    obtain ⟨u, rfl⟩ := σ.surjective a
    rw [hz u, stdSimplex.map_coe, FunOnFinite.linearMap_apply_apply]
    refine (Finset.sum_eq_single_of_mem u (by simp) fun b hb hne => ?_).trans rfl
    exact absurd (σ.injective (by simpa using hb)) hne
  exact (congrArg T'.toHomeomorph (Subtype.ext e.symm)).trans (h _ z.2 (e ▸ z'.2))

end ShortProofs.TuraevViro

namespace ShortProofs.TuraevViroExtended.Pieces.Piece

open ShortProofs.TuraevViro (IsDisjointUnion point_of_map)
open TuraevViro.Excision (spaceCast spaceCast_spaceCast)

variable (k : Type w) [Field k] [IsAlgClosed k] {C : Type u} [Category.{v} C] [Preadditive C]
  [Linear k C] [MonoidalCategory C] [MonoidalPreadditive C] [MonoidalLinear k C] [RigidCategory C]
  [PivotalCategoryB C] [IsSpherical C] [IsFusion k C]
  (r : {r : TensorCat.SimpleClass C → k // ∀ i, r i ^ 2 • 𝟙 (𝟙_ C) = PivotalCategoryB.dim i.out})

section States

variable {n n₁ n₂ n₃ n₄ n₅ : ℕ} {ι ι₁ ι₂ ι₃ ι₄ ι₅ : Type}
  {K : PreAbstractSimplicialComplex (Fin n)} {O : Set (Fin 3 → Fin n)} {v : ι → Fin n}
  {K₁ : PreAbstractSimplicialComplex (Fin n₁)} {O₁ : Set (Fin 3 → Fin n₁)} {v₁ : ι₁ → Fin n₁}
  {K₂ : PreAbstractSimplicialComplex (Fin n₂)} {O₂ : Set (Fin 3 → Fin n₂)} {v₂ : ι₂ → Fin n₂}
  {K₃ : PreAbstractSimplicialComplex (Fin n₃)} {O₃ : Set (Fin 3 → Fin n₃)} {v₃ : ι₃ → Fin n₃}
  {K₄ : PreAbstractSimplicialComplex (Fin n₄)} {O₄ : Set (Fin 3 → Fin n₄)} {v₄ : ι₄ → Fin n₄}
  {K₅ : PreAbstractSimplicialComplex (Fin n₅)} {O₅ : Set (Fin 3 → Fin n₅)} {v₅ : ι₅ → Fin n₅}
  {S : DiscClosure K O v} {S₁ : DiscClosure K₁ O₁ v₁} {S₂ : DiscClosure K₂ O₂ v₂}
  {S₃ : DiscClosure K₃ O₃ v₃} {S₄ : DiscClosure K₄ O₄ v₄} {S₅ : DiscClosure K₅ O₅ v₅}

/-- Renaming by the identity does not move a vector. -/
theorem rangeRelabel_refl (hr : ∀ i, r.1 (SimpleClass.dual k i) = r.1 i)
    (R : IsRelabelling S S (Equiv.refl _) (Equiv.refl ι)) (Y : ι → Center C)
    (x : LinearMap.range (S.projector k (Y ∘ Equiv.refl ι) r)) :
    R.rangeRelabel k r Y x = x :=
  Subtype.ext (IsRelabelling.relabel_refl_discs k Y r hr R x.1)

/-- The identity relabels a surface to itself. -/
theorem isRelabelling_refl : IsRelabelling S S (Equiv.refl _) (Equiv.refl ι) :=
  IsRelabelling.of_marked_eq S S rfl rfl _ fun _ => rfl

/-- The union of two vectors in the other order. -/
theorem rangeUnion_symm {i₁ : Fin n₁ → Fin n} {i₂ : Fin n₂ → Fin n} {j₁ : ι₁ → ι} {j₂ : ι₂ → ι}
    (h : IsDisjointUnion S S₁ S₂ i₁ i₂ j₁ j₂) (Y : ι → Center C)
    (a : LinearMap.range (S₁.projector k (Y ∘ j₁) r))
    (b : LinearMap.range (S₂.projector k (Y ∘ j₂) r)) :
    h.symm.rangeUnion k Y r (b ⊗ₜ a) = h.rangeUnion k Y r (a ⊗ₜ b) :=
  Subtype.ext (h.spaceUnion_symm k Y a.1 b.1)

/-- The union commutes with a relabelling which keeps the parts, at equal colours. -/
theorem rangeRelabel_rangeUnion_parts (hr : ∀ i, r.1 (SimpleClass.dual k i) = r.1 i)
    {i₁ : Fin n₁ → Fin n} {i₂ : Fin n₂ → Fin n} {j₁ : ι₁ → ι} {j₂ : ι₂ → ι}
    (h : IsDisjointUnion S S₁ S₂ i₁ i₂ j₁ j₂) {i₁' : Fin n₁ → Fin n₄} {i₂' : Fin n₂ → Fin n₄}
    {j₁' : ι₁ → ι₄} {j₂' : ι₂ → ι₄} (h' : IsDisjointUnion S₄ S₁ S₂ i₁' i₂' j₁' j₂')
    {σ : Fin n ≃ Fin n₄} {e : ι ≃ ι₄} (R : IsRelabelling S S₄ σ e)
    (hσ₁ : ∀ x, σ (i₁ x) = i₁' x) (hσ₂ : ∀ x, σ (i₂ x) = i₂' x) (he₁ : ∀ c, e (j₁ c) = j₁' c)
    (he₂ : ∀ c, e (j₂ c) = j₂' c) {Z₀ : ι → Center C} {Z : ι₄ → Center C} (hZ : Z₀ = Z ∘ e)
    {A₀ : ι₁ → Center C} {B₀ : ι₂ → Center C} (hA₀ : A₀ = Z₀ ∘ j₁) (hB₀ : B₀ = Z₀ ∘ j₂)
    (hA : A₀ = Z ∘ j₁') (hB : B₀ = Z ∘ j₂') (a : LinearMap.range (S₁.projector k A₀ r))
    (b : LinearMap.range (S₂.projector k B₀ r)) :
    R.rangeRelabel k r Z (rangeCast k S r hZ (h.rangeUnion k Z₀ r
        (rangeCast k S₁ r hA₀ a ⊗ₜ rangeCast k S₂ r hB₀ b))) =
      h'.rangeUnion k Z r (rangeCast k S₁ r hA a ⊗ₜ rangeCast k S₂ r hB b) := by
  have key := rangeRelabel_rangeUnion_cast k r hr h h' (π₁ := Equiv.refl _) (π₂ := Equiv.refl _)
    (e₁ := Equiv.refl _) (e₂ := Equiv.refl _) hσ₁ hσ₂ he₁ he₂ R isRelabelling_refl
    isRelabelling_refl hZ hA₀ hB₀ hA hB (ha := rfl) (hb := rfl) a b
  refine key.trans (congrArg₂ (fun x y => h'.rangeUnion k Z r
    (rangeCast k S₁ r hA x ⊗ₜ rangeCast k S₂ r hB y)) ?_ ?_)
  · exact (rangeRelabel_refl k r hr isRelabelling_refl A₀ _).trans rfl
  · exact (rangeRelabel_refl k r hr isRelabelling_refl B₀ _).trans rfl

variable {a₁ : Fin n₁ → Fin n₄} {a₂ : Fin n₂ → Fin n₄} {p₁ : ι₁ → ι₄} {p₂ : ι₂ → ι₄}
  {b₂ : Fin n₂ → Fin n₅} {b₃ : Fin n₃ → Fin n₅} {q₂ : ι₂ → ι₅} {q₃ : ι₃ → ι₅}
  {d₁ : Fin n₁ → Fin n} {d₅ : Fin n₅ → Fin n} {s₁ : ι₁ → ι} {s₅ : ι₅ → ι}
  {c₄ : Fin n₄ → Fin n} {t₄ : ι₄ → ι}

/-- The two groupings of unions of vectors, at equal colours. -/
theorem rangeUnion_assoc_cast (ha : IsDisjointUnion S₄ S₁ S₂ a₁ a₂ p₁ p₂)
    (hb : IsDisjointUnion S₅ S₂ S₃ b₂ b₃ q₂ q₃) (hd : IsDisjointUnion S S₁ S₅ d₁ d₅ s₁ s₅)
    (hc : IsDisjointUnion S S₄ S₃ c₄ (d₅ ∘ b₃) t₄ (s₅ ∘ q₃)) (h₁ : c₄ ∘ a₁ = d₁)
    (h₂ : c₄ ∘ a₂ = d₅ ∘ b₂) (g₁ : t₄ ∘ p₁ = s₁) (g₂ : t₄ ∘ p₂ = s₅ ∘ q₂) (Z : ι → Center C)
    {Y₄ : ι₄ → Center C} {Y₅ : ι₅ → Center C} {Y₁ : ι₁ → Center C} {Y₂ : ι₂ → Center C}
    {Y₃ : ι₃ → Center C} (e₄ : Y₄ = Z ∘ t₄) (e₅ : Y₅ = Z ∘ s₅) (e₁ : Y₁ = Y₄ ∘ p₁)
    (e₂ : Y₂ = Y₄ ∘ p₂) (e₁' : Y₁ = Z ∘ s₁) (e₂' : Y₂ = Y₅ ∘ q₂) (e₃ : Y₃ = Z ∘ (s₅ ∘ q₃))
    (e₃' : Y₃ = Y₅ ∘ q₃) (x : LinearMap.range (S₁.projector k Y₁ r))
    (y : LinearMap.range (S₂.projector k Y₂ r)) (z : LinearMap.range (S₃.projector k Y₃ r))
    {w : LinearMap.range (S₄.projector k Y₄ r)}
    (hw : w = ha.rangeUnion k Y₄ r (rangeCast k S₁ r e₁ x ⊗ₜ rangeCast k S₂ r e₂ y))
    {w' : LinearMap.range (S₅.projector k Y₅ r)}
    (hw' : w' = hb.rangeUnion k Y₅ r (rangeCast k S₂ r e₂' y ⊗ₜ rangeCast k S₃ r e₃' z)) :
    hc.rangeUnion k Z r (rangeCast k S₄ r e₄ w ⊗ₜ rangeCast k S₃ r e₃ z) =
      hd.rangeUnion k Z r (rangeCast k S₁ r e₁' x ⊗ₜ rangeCast k S₅ r e₅ w') := by
  subst hw hw'
  subst e₄ e₅ e₁ e₂
  subst e₃
  exact Subtype.ext (ha.spaceUnion_assoc hb hd h₁ h₂ g₁ g₂ k Z hc x.1 y.1 z.1)

end States

variable {M N M' N' M'' N'' : BordismB.ClosedOrientedManifold 1} {A : MarkedCurve M}
  {B : MarkedCurve N} {A' : MarkedCurve M'} {B' : MarkedCurve N'} {A'' : MarkedCurve M''}
  {B'' : MarkedCurve N''} {f : BordismB M N} {f' : BordismB M' N'} {f'' : BordismB M'' N''}
  {P : Piece A B f} {Q : Piece A' B' f'} {R : Piece A'' B'' f''}

namespace IsUnion

variable {U : Piece (A.sum A') (B.sum B') (f.sum f')}
  {i₁ : Fin P.surface.triangulation.numVertices → Fin U.surface.triangulation.numVertices}
  {i₂ : Fin Q.surface.triangulation.numVertices → Fin U.surface.triangulation.numVertices}

set_option maxRecDepth 4096 in
set_option maxHeartbeats 1000000 in
-- the colours of the letters are compared through the union
/-- **A union moved to a surface which is the union of the same parts.** -/
theorem moveVector_unionEquiv (hr : ∀ i, r.1 (SimpleClass.dual k i) = r.1 i)
    {M₁ N₁ : BordismB.ClosedOrientedManifold 1} {A₁ : MarkedCurve M₁} {B₁ : MarkedCurve N₁}
    {f₁ : BordismB M₁ N₁} {W : Piece A₁ B₁ f₁} (hU : IsUnion U P Q i₁ i₂)
    {σ : Fin U.surface.triangulation.numVertices ≃ Fin W.surface.triangulation.numVertices}
    {ea : (A.sum A').Letter ≃ A₁.Letter} {eb : (B.sum B').Letter ≃ B₁.Letter}
    (S : IsRelabelling U.surface.closure W.surface.closure σ (eb.sumCongr ea))
    {k₁ : Fin P.surface.triangulation.numVertices → Fin W.surface.triangulation.numVertices}
    {k₂ : Fin Q.surface.triangulation.numVertices → Fin W.surface.triangulation.numVertices}
    {t₁ : (B.sum A.reverse).Letter → (B₁.sum A₁.reverse).Letter}
    {t₂ : (B'.sum A'.reverse).Letter → (B₁.sum A₁.reverse).Letter}
    (hW : IsDisjointUnion W.surface.closure P.surface.closure Q.surface.closure k₁ k₂ t₁ t₂)
    (hσ₁ : ∀ x, σ (i₁ x) = k₁ x) (hσ₂ : ∀ x, σ (i₂ x) = k₂ x)
    (he₁ : ∀ c, eb.sumCongr ea (leftLetter c) = t₁ c)
    (he₂ : ∀ c, eb.sumCongr ea (rightLetter c) = t₂ c)
    {Y : B.Letter → Center C} {Y' : B'.Letter → Center C} {X : A.Letter → Center C}
    {X' : A'.Letter → Center C} {Y₁ : B₁.Letter → Center C} {X₁ : A₁.Letter → Center C}
    (hY : Sum.elim Y Y' = Y₁ ∘ eb) (hX : Sum.elim X X' = X₁ ∘ ea)
    (h₁ : Sum.elim Y X = Sum.elim Y₁ X₁ ∘ t₁) (h₂ : Sum.elim Y' X' = Sum.elim Y₁ X₁ ∘ t₂)
    (x : P.space k r Y X) (y : Q.space k r Y' X') :
    moveVector k r S hY hX (hU.unionEquiv k r Y Y' X X' (x ⊗ₜ y)) =
      hW.rangeUnion k (Sum.elim Y₁ X₁) r
        (rangeCast k P.surface.closure r h₁ x ⊗ₜ rangeCast k Q.surface.closure r h₂ y) := by
  rw [hU.unionEquiv_tmul]
  exact (moveVector_apply k r S hY hX _).trans
    (rangeRelabel_rangeUnion_parts k r hr hU.isSumSurface.closure hW S hσ₁ hσ₂ he₁ he₂
      (colours_sumCongr hY hX) (colours_left Y Y' X X') (colours_right Y Y' X X') h₁ h₂ x y)

set_option maxRecDepth 4096 in
set_option maxHeartbeats 1000000 in
-- the colours of the letters of the two unions are compared through the exchange
/-- **A union moves along the exchange of the summands to the union in the other order.** -/
theorem exists_comm_moveVector (hr : ∀ i, r.1 (SimpleClass.dual k i) = r.1 i)
    {V : Piece (A'.sum A) (B'.sum B) (f'.sum f)}
    {l₁ : Fin Q.surface.triangulation.numVertices → Fin V.surface.triangulation.numVertices}
    {l₂ : Fin P.surface.triangulation.numVertices → Fin V.surface.triangulation.numVertices}
    (hU : IsUnion U P Q i₁ i₂) (hV : IsUnion V Q P l₁ l₂) :
    ∃ (σ : Fin U.surface.triangulation.numVertices ≃ Fin V.surface.triangulation.numVertices)
      (S : IsRelabelling U.surface.closure V.surface.closure σ
        ((Equiv.sumComm B.Letter B'.Letter).sumCongr (Equiv.sumComm A.Letter A'.Letter))),
      (∀ s, s.image σ ∈ V.surface.triangulation.faces ↔ s ∈ U.surface.triangulation.faces) ∧
      (∀ (z : U.surface.triangulation.complex.stdRealization)
        (z' : V.surface.triangulation.complex.stdRealization),
        (∀ u, (z' : Fin V.surface.triangulation.numVertices → ℝ) (σ u) =
          (z : Fin U.surface.triangulation.numVertices → ℝ) u) →
        V.surface.triangulation.toHomeomorph z' =
          Equiv.sumComm f.carrier f'.carrier (U.surface.triangulation.toHomeomorph z)) ∧
      (∀ j, ∀ d ∈ walk U.surface.closure.toMap (U.surface.closure.base.1 (Sum.inr j)),
        (d.1.2 < d.1.1 ↔ σ d.1.2 < σ d.1.1)) ∧
      ∀ {Y : B.Letter → Center C} {Y' : B'.Letter → Center C} {X : A.Letter → Center C}
        {X' : A'.Letter → Center C}
        (hY : Sum.elim Y Y' = Sum.elim Y' Y ∘ Equiv.sumComm B.Letter B'.Letter)
        (hX : Sum.elim X X' = Sum.elim X' X ∘ Equiv.sumComm A.Letter A'.Letter)
        (x : P.space k r Y X) (y : Q.space k r Y' X'),
        moveVector k r S hY hX (hU.unionEquiv k r Y Y' X X' (x ⊗ₜ y)) =
          hV.unionEquiv k r Y' Y X' X (y ⊗ₜ x) := by
  let hu := hU.isSumSurface
  let hv := hV.isSumSurface
  obtain ⟨σ, e, S, hσ₁, hσ₂, he₁, he₂⟩ :=
    IsRelabelling.exists_union hu.closure hv.closure.symm isRelabelling_refl isRelabelling_refl
  have hc₁ : σ ∘ i₁ = l₂ := funext hσ₁
  have hc₂ : σ ∘ i₂ = l₁ := funext hσ₂
  obtain rfl : e =
      (Equiv.sumComm B.Letter B'.Letter).sumCongr (Equiv.sumComm A.Letter A'.Letter) := by
    refine Equiv.ext fun c => ?_
    obtain ⟨d | d, rfl⟩ := (bijective_letters (A := A) (B := B) (A' := A') (B' := B')).2 c
    · exact (he₁ d).trans (by cases d <;> rfl)
    · exact (he₂ d).trans (by cases d <;> rfl)
  refine ⟨σ, S, hu.triangulation.image_mem_iff_of_comp σ (fun s => ?_) hc₁ hc₂, ?_, ?_, ?_⟩
  · exact (hv.triangulation.faces_iff s).trans or_comm
  · refine point_of_map σ (hu.triangulation.point_map
      (Φ := Equiv.sumComm f.carrier f'.carrier) ?_ ?_)
    · rw [hc₁]
      exact hv.triangulation.point_right
    · rw [hc₂]
      exact hv.triangulation.point_left
  · exact fun j d _ => hu.triangulation.lt_iff_of_comp
      (hc₁.symm ▸ hv.triangulation.strictMono_right)
      (hc₂.symm ▸ hv.triangulation.strictMono_left)
      (Finset.pair_comm d.1.1 d.1.2 ▸ d.2.2)
  · intro Y Y' X X' hY hX x y
    refine (hU.moveVector_unionEquiv k r hr S hv.closure.symm hσ₁ hσ₂ he₁ he₂ hY hX
      (colours_right Y' Y X' X) (colours_left Y' Y X' X) x y).trans ?_
    rw [hV.unionEquiv_tmul]
    exact rangeUnion_symm k r hv.closure _ _ _

variable {V : Piece ((A.sum A').sum A'') ((B.sum B').sum B'') ((f.sum f').sum f'')}
  {c₁ : Fin U.surface.triangulation.numVertices → Fin V.surface.triangulation.numVertices}
  {c₂ : Fin R.surface.triangulation.numVertices → Fin V.surface.triangulation.numVertices}
  {U' : Piece (A'.sum A'') (B'.sum B'') (f'.sum f'')}
  {b₂ : Fin Q.surface.triangulation.numVertices → Fin U'.surface.triangulation.numVertices}
  {b₃ : Fin R.surface.triangulation.numVertices → Fin U'.surface.triangulation.numVertices}
  {V' : Piece (A.sum (A'.sum A'')) (B.sum (B'.sum B'')) (f.sum (f'.sum f''))}
  {d₁ : Fin P.surface.triangulation.numVertices → Fin V'.surface.triangulation.numVertices}
  {d₅ : Fin U'.surface.triangulation.numVertices → Fin V'.surface.triangulation.numVertices}

set_option maxRecDepth 4096 in
set_option maxHeartbeats 1000000 in
-- the colours of the letters of the four unions are compared through the regrouping
/-- **The union of three pieces moves along the regrouping to the other grouping.** -/
theorem exists_assoc_moveVector (hr : ∀ i, r.1 (SimpleClass.dual k i) = r.1 i)
    (hU : IsUnion U P Q i₁ i₂) (hV : IsUnion V U R c₁ c₂) (hU' : IsUnion U' Q R b₂ b₃)
    (hV' : IsUnion V' P U' d₁ d₅) :
    ∃ (σ : Fin V.surface.triangulation.numVertices ≃ Fin V'.surface.triangulation.numVertices)
      (S : IsRelabelling V.surface.closure V'.surface.closure σ
        ((Equiv.sumAssoc B.Letter B'.Letter B''.Letter).sumCongr
          (Equiv.sumAssoc A.Letter A'.Letter A''.Letter))),
      (∀ s, s.image σ ∈ V'.surface.triangulation.faces ↔ s ∈ V.surface.triangulation.faces) ∧
      (∀ (z : V.surface.triangulation.complex.stdRealization)
        (z' : V'.surface.triangulation.complex.stdRealization),
        (∀ u, (z' : Fin V'.surface.triangulation.numVertices → ℝ) (σ u) =
          (z : Fin V.surface.triangulation.numVertices → ℝ) u) →
        V'.surface.triangulation.toHomeomorph z' =
          Equiv.sumAssoc f.carrier f'.carrier f''.carrier
            (V.surface.triangulation.toHomeomorph z)) ∧
      (∀ j, ∀ d ∈ walk V.surface.closure.toMap (V.surface.closure.base.1 (Sum.inr j)),
        (d.1.2 < d.1.1 ↔ σ d.1.2 < σ d.1.1)) ∧
      ∀ {Y : B.Letter → Center C} {Y' : B'.Letter → Center C} {Y'' : B''.Letter → Center C}
        {X : A.Letter → Center C} {X' : A'.Letter → Center C} {X'' : A''.Letter → Center C}
        (hY : Sum.elim (Sum.elim Y Y') Y'' =
          Sum.elim Y (Sum.elim Y' Y'') ∘ Equiv.sumAssoc B.Letter B'.Letter B''.Letter)
        (hX : Sum.elim (Sum.elim X X') X'' =
          Sum.elim X (Sum.elim X' X'') ∘ Equiv.sumAssoc A.Letter A'.Letter A''.Letter)
        (x : P.space k r Y X) (y : Q.space k r Y' X') (z : R.space k r Y'' X''),
        moveVector k r S hY hX (hV.unionEquiv k r (Sum.elim Y Y') Y'' (Sum.elim X X') X''
            (hU.unionEquiv k r Y Y' X X' (x ⊗ₜ y) ⊗ₜ z)) =
          hV'.unionEquiv k r Y (Sum.elim Y' Y'') X (Sum.elim X' X'')
            (x ⊗ₜ hU'.unionEquiv k r Y' Y'' X' X'' (y ⊗ₜ z)) := by
  classical
  obtain ⟨σ, hσ, hσ₁, hσ₂, hσ₃, hW, R', hpt⟩ := exists_assoc hU hV hU' hV'
  have S : IsRelabelling V.surface.closure V'.surface.closure σ
      ((Equiv.sumAssoc B.Letter B'.Letter B''.Letter).sumCongr
        (Equiv.sumAssoc A.Letter A'.Letter A''.Letter)) := R'
  refine ⟨σ, S, fun s => ?_, fun z z' hz => point_of_map σ hpt z z' hz,
    fun j d _ => hσ.lt_iff_lt.symm, ?_⟩
  · refine hV.isSumSurface.triangulation.image_mem_iff_of_comp σ (fun s => ?_) rfl (funext hσ₃) s
    rw [hV'.isSumSurface.triangulation.faces_iff]
    constructor
    · rintro (⟨t, ht, rfl⟩ | ⟨t, ht, rfl⟩)
      · refine Or.inl ⟨t.image i₁,
          (hU.isSumSurface.triangulation.image_left_mem_iff t).2 ht, ?_⟩
        rw [Finset.image_image]
        exact congrArg (fun f => t.image f) (funext hσ₁)
      · rcases (hU'.isSumSurface.triangulation.faces_iff t).1 ht with ⟨u, hu, rfl⟩ | ⟨u, hu, rfl⟩
        · refine Or.inl ⟨u.image i₂,
            (hU.isSumSurface.triangulation.image_right_mem_iff u).2 hu, ?_⟩
          rw [Finset.image_image, Finset.image_image]
          exact congrArg (fun f => u.image f) (funext hσ₂)
        · exact Or.inr ⟨u, hu, by rw [Finset.image_image]; rfl⟩
    · rintro (⟨t, ht, rfl⟩ | ⟨t, ht, rfl⟩)
      · rcases (hU.isSumSurface.triangulation.faces_iff t).1 ht with ⟨u, hu, rfl⟩ | ⟨u, hu, rfl⟩
        · exact Or.inl ⟨u, hu, by
            rw [Finset.image_image]
            exact congrArg (fun f => u.image f) (funext hσ₁).symm⟩
        · refine Or.inr ⟨u.image b₂,
            (hU'.isSumSurface.triangulation.image_left_mem_iff u).2 hu, ?_⟩
          rw [Finset.image_image, Finset.image_image]
          exact congrArg (fun f => u.image f) (funext hσ₂).symm
      · exact Or.inr ⟨t.image b₃,
          (hU'.isSumSurface.triangulation.image_right_mem_iff t).2 ht, Finset.image_image⟩
  · intro Y Y' Y'' X X' X'' hY hX x y z
    have hcol : Sum.elim (Sum.elim Y Y') (Sum.elim X X') =
        Sum.elim (Sum.elim Y (Sum.elim Y' Y'')) (Sum.elim X (Sum.elim X' X'')) ∘ pairLetter :=
      funext fun c => by rcases c with (c | c) | (c | c) <;> rfl
    have hcol₃ : Sum.elim Y'' X'' =
        Sum.elim (Sum.elim Y (Sum.elim Y' Y'')) (Sum.elim X (Sum.elim X' X'')) ∘
          (rightLetter ∘ rightLetter) :=
      funext fun c => by rcases c with c | c <;> rfl
    have e₁ := hU.unionEquiv_tmul r Y Y' X X' x y
    generalize hU.unionEquiv k r Y Y' X X' (x ⊗ₜ[k] y) = w at e₁ ⊢
    have e₂ := hU'.unionEquiv_tmul r Y' Y'' X' X'' y z
    generalize hU'.unionEquiv k r Y' Y'' X' X'' (y ⊗ₜ[k] z) = w' at e₂ ⊢
    refine (hV.moveVector_unionEquiv k r hr S hW (fun _ => rfl) hσ₃
      (fun c => by rcases c with (c | c) | (c | c) <;> rfl)
      (fun c => by rcases c with c | c <;> rfl) hY hX hcol hcol₃ w z).trans ?_
    refine Eq.trans ?_ (hV'.unionEquiv_tmul r _ _ _ _ x w').symm
    exact rangeUnion_assoc_cast k r hU.isSumSurface.closure hU'.isSumSurface.closure
      hV'.isSumSurface.closure hW (funext hσ₁) (funext hσ₂)
      (funext fun c => by rcases c with c | c <;> rfl)
      (funext fun c => by rcases c with c | c <;> rfl) _ hcol
      (colours_right (A := A) (B := B) (A' := A'.sum A'') (B' := B'.sum B'') Y (Sum.elim Y' Y'') X
        (Sum.elim X' X''))
      (colours_left Y Y' X X') (colours_right Y Y' X X')
      (colours_left (A := A) (B := B) (A' := A'.sum A'') (B' := B'.sum B'') Y (Sum.elim Y' Y'') X
        (Sum.elim X' X''))
      (colours_left Y' Y'' X' X'') hcol₃ (colours_right Y' Y'' X' X'') x y z e₁ e₂

end IsUnion

end ShortProofs.TuraevViroExtended.Pieces.Piece

end
