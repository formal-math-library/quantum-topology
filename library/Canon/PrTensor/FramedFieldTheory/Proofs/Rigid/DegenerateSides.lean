/-
Triangles with a short side in the component of an identity arrow.
-/
import Canon.HigherCat.HoCat.Witnesses.IsoEquivalent
import Canon.Lemmas.HigherCat.ArrowVertex
import Canon.Lemmas.HigherCat.InvertibleTriangle
import Canon.PrTensor.FramedFieldTheory.Proofs.Part.EdgeClass

/-!
# Sides in the component of an identity arrow

In a Segal space a triangle one of whose short sides lies in the component of a degenerate arrow
has its long side in the component of the other short side. In a complete fold Segal space the
vertex of an invertible arrow lies in such a component, so composing with invertible arrows keeps
the component of the vertex of an arrow.

* `BraidedDualizability.FFT.π₀_δ_one_eq_δ_zero`, `π₀_δ_one_eq_δ_two`: the two triangles.
* `BraidedDualizability.FFT.exists_π₀_arrowVertex_eq_σ`: invertible arrows.
* `BraidedDualizability.FFT.π₀_arrowVertex_conj`: composing with invertible arrows.
-/

noncomputable section

universe v

open CategoryTheory Simplicial Opposite MonoidalCategory CartesianMonoidalCategory

namespace BraidedDualizability.FFT

open HigherCat

section Triangles

variable {Z : SimplicialObject SSet.{v}}

/-- Along the paths of ends of a path of arrows the class of the first arrow is that of the
second. -/
theorem pathEquiv_mk_point_of_path [SSet.KanComplex (Z _⦋1⦌)]
    [SSet.KanComplex (Z _⦋0⦌ ⊗ Z _⦋0⦌)] {a b : (Z _⦋1⦌) _⦋0⦌} (σ : Δ[1] ⟶ Z _⦋1⦌)
    (hσ₀ : intervalVertex 0 ≫ σ = SSet.const a) (hσ₁ : intervalVertex 1 ≫ σ = SSet.const b)
    {x y x' y' : (Z _⦋0⦌) _⦋0⦌} (hx : edgeSource Z a = x) (hy : edgeTarget Z a = y)
    (hx' : edgeSource Z b = x') (hy' : edgeTarget Z b = y') :
    ∃ (h₁ : intervalVertex 0 ≫ σ ≫ Z.map (SimplexCategory.const ⦋0⦌ ⦋1⦌ 0).op = SSet.const x)
      (h₂ : intervalVertex 1 ≫ σ ≫ Z.map (SimplexCategory.const ⦋0⦌ ⦋1⦌ 0).op = SSet.const x')
      (h₃ : intervalVertex 0 ≫ σ ≫ Z.map (SimplexCategory.const ⦋0⦌ ⦋1⦌ 1).op = SSet.const y)
      (h₄ : intervalVertex 1 ≫ σ ≫ Z.map (SimplexCategory.const ⦋0⦌ ⦋1⦌ 1).op = SSet.const y'),
      mapSpace.pathEquiv Z _ _ h₁ h₂ h₃ h₄ (SSet.π₀.mk (mapSpace.point Z a hx hy)) =
        SSet.π₀.mk (mapSpace.point Z b hx' hy') := by
  subst hx hy hx' hy'
  refine ⟨by rw [reassoc_of% hσ₀, SSet.const_comp], by rw [reassoc_of% hσ₁, SSet.const_comp],
    by rw [reassoc_of% hσ₀, SSet.const_comp], by rw [reassoc_of% hσ₁, SSet.const_comp], ?_⟩
  have gen : ∀ (γ : Δ[1] ⟶ Z _⦋0⦌ ⊗ Z _⦋0⦌)
      (_ : γ = σ ≫ lift (Z.map (SimplexCategory.const ⦋0⦌ ⦋1⦌ 0).op)
        (Z.map (SimplexCategory.const ⦋0⦌ ⦋1⦌ 1).op))
      (h₀ : lift (SSet.const (edgeSource Z a)) (SSet.const (edgeTarget Z a)) ≫ 𝟙 _ =
        intervalVertex 0 ≫ γ)
      (h₁ : lift (SSet.const (edgeSource Z b)) (SSet.const (edgeTarget Z b)) ≫ 𝟙 _ =
        intervalVertex 1 ≫ γ),
      hoPullback.pathEquiv _ γ h₀ h₁ (SSet.π₀.mk (mapSpace.ofEdge Z a)) =
        SSet.π₀.mk (mapSpace.ofEdge Z b) := by
    rintro γ rfl h₀ h₁
    exact hoPullback.pathEquiv_mk_lift _ σ hσ₀ hσ₁ h₀ h₁ (mapSpace.ofEdge_comm Z a)
      (mapSpace.ofEdge_comm Z b)
  exact gen _ (comp_lift _ _ _).symm _ _

/-- The component under the class of an arrow with constant paths is that of the arrow. -/
theorem mapπ₀_fst_mk_point {x y : (Z _⦋0⦌) _⦋0⦌} (e : (Z _⦋1⦌) _⦋0⦌) (hx : edgeSource Z e = x)
    (hy : edgeTarget Z e = y) :
    SSet.mapπ₀ (hoPullback.fst _ _) (SSet.π₀.mk (mapSpace.point Z e hx hy)) = SSet.π₀.mk e := by
  subst hx hy
  exact HoArrow.edgeClass_ofEdge e

variable (hZ : IsSegalSpace Z) (t : (Z _⦋2⦌) _⦋0⦌) {z : (Z _⦋0⦌) _⦋0⦌}

include hZ

/-- If the first short side of a triangle is in the component of a degenerate arrow, the long
side is in that of the second short side. -/
theorem π₀_δ_one_eq_δ_zero
    (h : SSet.π₀.mk ((Z.δ 2).app (op ⦋0⦌) t) = SSet.π₀.mk ((Z.σ 0).app (op ⦋0⦌) z)) :
    SSet.π₀.mk ((Z.δ 1).app (op ⦋0⦌) t) = SSet.π₀.mk ((Z.δ 0).app (op ⦋0⦌) t) := by
  have := hZ.1 0
  have := hZ.1 1
  have := hZ.1 2
  have := kanComplex_tensor (Z _⦋0⦌) (Z _⦋0⦌)
  have := kanComplex_tensor (Z _⦋0⦌) (Z _⦋0⦌ ⊗ Z _⦋0⦌)
  obtain ⟨ed⟩ := nonempty_edge_of_π₀_mk_eq (Z _⦋1⦌) h
  obtain ⟨h₁, h₂, h₃, h₄, key⟩ := pathEquiv_mk_point_of_path _
    (intervalVertex_zero_comp_edge ed) (intervalVertex_one_comp_edge ed)
    (x := triangleVertex Z t 0) (y := triangleVertex Z t 1) (edgeSource_δ Z t 2)
    (edgeTarget_δ Z t 2) (mapSpace.edgeSource_σ Z z) (mapSpace.edgeTarget_σ Z z)
  rw [← mapSpace.idPoint_eq_point] at key
  have hR : ∀ i, intervalVertex i ≫ (SSet.const (triangleVertex Z t 2) : Δ[1] ⟶ Z _⦋0⦌) =
      SSet.const (triangleVertex Z t 2) := fun i => SSet.comp_const _ _
  have k := (isComposite_pathEquiv_iff Z _ _ (SSet.const (triangleVertex Z t 2)) h₁ h₂ h₃ h₄
    (hR 0) (hR 1) _ _ _).1 ⟨compSpace.point Z t rfl rfl rfl,
      congrArg SSet.π₀.mk (compSpace.first_point Z t rfl rfl rfl),
      congrArg SSet.π₀.mk (compSpace.second_point Z t rfl rfl rfl),
      congrArg SSet.π₀.mk (compSpace.composite_point Z t rfl rfl rfl)⟩
  rw [key] at k
  have e := (SegalComposition.existsUnique hZ _ _).unique k
    (isComposite_idPoint_left Z (hZ.1 0) _)
  have e' := congrArg (SSet.mapπ₀ (hoPullback.fst _ _)) e
  rw [mapπ₀_fst_pathEquiv, mapπ₀_fst_pathEquiv] at e'
  exact (mapπ₀_fst_mk_point _ _ _).symm.trans (e'.trans (mapπ₀_fst_mk_point _ _ _))

/-- If the second short side of a triangle is in the component of a degenerate arrow, the long
side is in that of the first short side. -/
theorem π₀_δ_one_eq_δ_two
    (h : SSet.π₀.mk ((Z.δ 0).app (op ⦋0⦌) t) = SSet.π₀.mk ((Z.σ 0).app (op ⦋0⦌) z)) :
    SSet.π₀.mk ((Z.δ 1).app (op ⦋0⦌) t) = SSet.π₀.mk ((Z.δ 2).app (op ⦋0⦌) t) := by
  have := hZ.1 0
  have := hZ.1 1
  have := hZ.1 2
  have := kanComplex_tensor (Z _⦋0⦌) (Z _⦋0⦌)
  have := kanComplex_tensor (Z _⦋0⦌) (Z _⦋0⦌ ⊗ Z _⦋0⦌)
  obtain ⟨ed⟩ := nonempty_edge_of_π₀_mk_eq (Z _⦋1⦌) h
  obtain ⟨h₁, h₂, h₃, h₄, key⟩ := pathEquiv_mk_point_of_path _
    (intervalVertex_zero_comp_edge ed) (intervalVertex_one_comp_edge ed)
    (x := triangleVertex Z t 1) (y := triangleVertex Z t 2) (edgeSource_δ Z t 0)
    (edgeTarget_δ Z t 0) (mapSpace.edgeSource_σ Z z) (mapSpace.edgeTarget_σ Z z)
  rw [← mapSpace.idPoint_eq_point] at key
  have hR : ∀ i, intervalVertex i ≫ (SSet.const (triangleVertex Z t 0) : Δ[1] ⟶ Z _⦋0⦌) =
      SSet.const (triangleVertex Z t 0) := fun i => SSet.comp_const _ _
  have k := (isComposite_pathEquiv_iff Z (SSet.const (triangleVertex Z t 0)) _ _ (hR 0) (hR 1)
    h₁ h₂ h₃ h₄ _ _ _).1 ⟨compSpace.point Z t rfl rfl rfl,
      congrArg SSet.π₀.mk (compSpace.first_point Z t rfl rfl rfl),
      congrArg SSet.π₀.mk (compSpace.second_point Z t rfl rfl rfl),
      congrArg SSet.π₀.mk (compSpace.composite_point Z t rfl rfl rfl)⟩
  rw [key] at k
  have e := (SegalComposition.existsUnique hZ _ _).unique k
    (isComposite_idPoint_right Z (hZ.1 0) _)
  have e' := congrArg (SSet.mapπ₀ (hoPullback.fst _ _)) e
  rw [mapπ₀_fst_pathEquiv, mapπ₀_fst_pathEquiv] at e'
  exact (mapπ₀_fst_mk_point _ _ _).symm.trans (e'.trans (mapπ₀_fst_mk_point _ _ _))

end Triangles

open HigherCat.NUpleSimplicialSpace

variable {n : ℕ} {X : NUpleSimplicialSpace.{v} (n + 1)} (hX : IsCompleteNFoldSegal X) {x y : X.Obj}

include hX

/-- Arrows with one class have their vertices in one component. -/
theorem π₀_arrowVertex_congr {g g' : (X.homSpace x y).Obj}
    (h : hoCat.homMk g = hoCat.homMk g') :
    SSet.π₀.mk (arrowVertex g) = SSet.π₀.mk (arrowVertex g') :=
  congrArg (SSet.mapπ₀ (arrowProj x y)) (π₀_mk_eq_of_homMk_eq hX h)

/-- Two composable arrows have a witness with their classes. -/
theorem exists_witness_of_classes {z : X.Obj} (f : (X.homSpace x y).Obj)
    (g : (X.homSpace y z).Obj) :
    ∃ t : (X.compSpace x y z).Obj, hoCat.homMk (objMap (X.compFirst x y z) t) = hoCat.homMk f ∧
      hoCat.homMk (objMap (X.compSecond x y z) t) = hoCat.homMk g ∧
      hoCat.homMk (objMap (X.compComposite x y z) t) = hoCat.homMk f ≫ hoCat.homMk g := by
  obtain ⟨w, ⟨t, h₁, h₂, -⟩, -⟩ := SegalComposition.existsUnique
    (isCompleteSegalSpace_zeroSlice hX).1 (x := X.objZero x) (y := X.objZero y) (z := X.objZero z)
    (SSet.π₀.mk f) (SSet.π₀.mk g)
  have key : ∀ s : (X.compSpace x y z).Obj,
      hoCat.homMk (objMap (X.compFirst x y z) s) = hoCat.homMk f →
      hoCat.homMk (objMap (X.compSecond x y z) s) = hoCat.homMk g →
      hoCat.homMk (objMap (X.compComposite x y z) s) = hoCat.homMk f ≫ hoCat.homMk g :=
    fun s e₁ e₂ => by rw [← e₁, ← e₂, hoCat.homMk_comp]
  exact ⟨t, hoCat.homMk_congr (hoCat.class_eq_of_π₀_mk_eq h₁),
    hoCat.homMk_congr (hoCat.class_eq_of_π₀_mk_eq h₂),
    key t (hoCat.homMk_congr (hoCat.class_eq_of_π₀_mk_eq h₁))
      (hoCat.homMk_congr (hoCat.class_eq_of_π₀_mk_eq h₂))⟩

/-- The vertex of an invertible arrow is in the component of a degenerate arrow. -/
theorem exists_π₀_arrowVertex_eq_σ (a : (X.homSpace x y).Obj) [IsIso (hoCat.homMk a)] :
    ∃ z : (X.zeroSlice _⦋0⦌) _⦋0⦌,
      SSet.π₀.mk (arrowVertex a) = SSet.π₀.mk ((X.zeroSlice.σ 0).app (op ⦋0⦌) z) := by
  have hZ := isCompleteSegalSpace_zeroSlice hX
  obtain ⟨r, hr⟩ := hoCat.exists_homMk_eq hZ.1 (inv (hoCat.homMk a))
  have unit : ∀ {p : X.Obj} (c : (X.homSpace p p).Obj), hoCat.homMk c = 𝟙 (hoCat.mk p) →
      IsInvertible X.zeroSlice (arrowVertex c) := fun {p} c hc =>
    (isInvertible_congr_of_π₀_mk_eq hZ.1.1 ((π₀_arrowVertex_congr hX
      (hc.trans (hoCat.homMk_idHom p).symm)).trans
        (congrArg SSet.π₀.mk (arrowVertex_idHom p)))).2 (isInvertible_degenerate _ _)
  obtain ⟨t, t₁, -, t₃⟩ := exists_witness_of_classes hX a r
  obtain ⟨t', -, t₂', t₃'⟩ := exists_witness_of_classes hX r a
  have h₁ := unit _ (t₃.trans (by rw [hr, IsIso.hom_inv_id]))
  have h₁' := unit _ (t₃'.trans (by rw [hr, IsIso.inv_hom_id]))
  rw [arrowVertex_compComposite] at h₁ h₁'
  have he := π₀_arrowVertex_congr hX (t₁.trans t₂'.symm)
  rw [arrowVertex_compFirst, arrowVertex_compSecond] at he
  have inv : IsInvertible X.zeroSlice (arrowVertex a) := by
    refine (isInvertible_congr_of_π₀_mk_eq hZ.1.1 ?_).1
      (HigherCat.isInvertible_of_triangles hZ.1 (witnessVertex t) (witnessVertex t') h₁ h₁' he)
    exact (congrArg SSet.π₀.mk (arrowVertex_compFirst t)).symm.trans
      (π₀_arrowVertex_congr hX t₁)
  have hmem : arrowVertex a ∈ (invSpace X.zeroSlice).obj (op ⦋0⦌) := fun i => by
    refine (congrArg (IsInvertible X.zeroSlice) ?_).mpr inv
    rw [show SimplexCategory.const ⦋0⦌ ⦋0⦌ i = 𝟙 _ from Subsingleton.elim _ _]
    exact CategoryTheory.Functor.map_id_apply (X.zeroSlice _⦋1⦌) _ _
  obtain ⟨c, hc⟩ := hZ.2.bijective_mapπ₀.2 (SSet.π₀.mk (X := invSpace X.zeroSlice) ⟨_, hmem⟩)
  obtain ⟨z, rfl⟩ := c.mk_surjective
  exact ⟨z, (congrArg (SSet.mapπ₀ (invSpace X.zeroSlice).ι) hc).symm⟩

/-- Composing with invertible arrows keeps the component of the vertex. -/
theorem π₀_arrowVertex_conj {x' y' : X.Obj} (a : (X.homSpace x x').Obj) [IsIso (hoCat.homMk a)]
    (g' : (X.homSpace x' y').Obj) (b : (X.homSpace y' y).Obj) [IsIso (hoCat.homMk b)]
    {g : (X.homSpace x y).Obj}
    (h : hoCat.homMk g = hoCat.homMk a ≫ hoCat.homMk g' ≫ hoCat.homMk b) :
    SSet.π₀.mk (arrowVertex g) = SSet.π₀.mk (arrowVertex g') := by
  have hZ := (isCompleteSegalSpace_zeroSlice hX).1
  obtain ⟨t', t₁', t₂', t₃'⟩ := exists_witness_of_classes hX g' b
  obtain ⟨t, t₁, t₂, t₃⟩ := exists_witness_of_classes hX a (objMap (X.compComposite x' y' y) t')
  obtain ⟨za, ha⟩ := exists_π₀_arrowVertex_eq_σ hX a
  obtain ⟨zb, hb⟩ := exists_π₀_arrowVertex_eq_σ hX b
  have ea : SSet.π₀.mk (arrowVertex (objMap (X.compComposite x x' y) t)) =
      SSet.π₀.mk (arrowVertex (objMap (X.compSecond x x' y) t)) := by
    rw [arrowVertex_compComposite, arrowVertex_compSecond]
    refine π₀_δ_one_eq_δ_zero hZ (witnessVertex t) (z := za) ?_
    exact (congrArg SSet.π₀.mk (arrowVertex_compFirst t)).symm.trans
      ((π₀_arrowVertex_congr hX t₁).trans ha)
  have eb : SSet.π₀.mk (arrowVertex (objMap (X.compComposite x' y' y) t')) =
      SSet.π₀.mk (arrowVertex (objMap (X.compFirst x' y' y) t')) := by
    rw [arrowVertex_compComposite, arrowVertex_compFirst]
    refine π₀_δ_one_eq_δ_two hZ (witnessVertex t') (z := zb) ?_
    exact (congrArg SSet.π₀.mk (arrowVertex_compSecond t')).symm.trans
      ((π₀_arrowVertex_congr hX t₂').trans hb)
  calc SSet.π₀.mk (arrowVertex g)
      = SSet.π₀.mk (arrowVertex (objMap (X.compComposite x x' y) t)) :=
        π₀_arrowVertex_congr hX (h.trans (by rw [t₃, t₃']))
    _ = _ := ea
    _ = SSet.π₀.mk (arrowVertex (objMap (X.compComposite x' y' y) t')) :=
        π₀_arrowVertex_congr hX t₂
    _ = _ := eb
    _ = _ := π₀_arrowVertex_congr hX t₁'

end BraidedDualizability.FFT

end
