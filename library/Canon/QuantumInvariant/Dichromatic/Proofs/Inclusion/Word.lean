/-
The weighted sum of the word of a combinatorial 4-manifold in included colours.
-/
import Canon.Other.Proofs.Lemmas.QuantumInvariant.CraneYetter.Formula
import Canon.QuantumInvariant.Dichromatic.Proofs.Inclusion.Networks
import Canon.QuantumInvariant.Dichromatic.Proofs.Inclusion.Weights
import Canon.QuantumInvariant.Dichromatic.Proofs.Invariance.Slide.Pair

/-!
# The weighted sum of the word under a full inclusion

Let `F` be a full inclusion of a ribbon fusion category `C` in a modular category `D`, keeping
braidings and twists.  The word of a combinatorial 4-manifold with the dimensions on the meridians
of the tetrahedra and the image of the Kirby colour of `C` on the triangles has as weighted sum
`N_D ^ n₃ N_C ^ (n₁ - n₀)` times the invariant of the manifold for `C`.

## Main results

* `HandleCalculus.Inclusion.weightedSum_word`: the weighted sum.
* `HandleCalculus.Inclusion.pairSum_word`: the number of rings beside strands with such a word as
  diagram.
-/

noncomputable section

open CategoryTheory MonoidalCategory Module
open Canon (SimpleClass SpatialFramedLink qdim sphericalDim craneYetterInvariant endScalar)
open Canon.SlicedTangle Canon.StateSum

namespace HandleCalculus.Inclusion

universe w v v' u u' t

variable {k : Type w} [Field k] [IsAlgClosed k]
  {C : Type u} [Category.{v} C] [Abelian C] [Linear k C] [MonoidalCategory C]
  [MonoidalPreadditive C] [MonoidalLinear k C] [RigidCategory C] [BraidedCategory C]
  [Canon.RibbonCategory C] [Canon.IsFusionCategory k C] [Canon.HasScalarEnd_o k (𝟙_ C)]
  [∀ s : SimpleClass C, Canon.HasScalarEnd_o k s.rep] [Fintype (SimpleClass C)]
  [NeZero (sphericalDim k C)]
  {D : Type u'} [Category.{v'} D] [Abelian D] [Linear k D] [MonoidalCategory D]
  [MonoidalPreadditive D] [MonoidalLinear k D] [RigidCategory D] [BraidedCategory D]
  [Canon.RibbonCategory D] [Canon.IsModularCategory k D] [Canon.HasScalarEnd_o k (𝟙_ D)]
  [∀ s : SimpleClass D, Canon.HasScalarEnd_o k s.rep] [Fintype (SimpleClass D)]
  (F : C ⥤ D) [F.Monoidal] [F.Additive] [F.Linear k] [F.Full] [F.Faithful]
  (hF : Canon.IsRibbonFunctor F)
  {V : Type t} [DecidableEq V] [Fintype V] (M : Canon.OrientedCombinatorialFourManifold V)

omit [IsAlgClosed k] [Canon.HasScalarEnd_o k (𝟙_ C)] [Fintype (SimpleClass C)]
  [NeZero (sphericalDim k C)] in
include hF in
open Classical in
/-- With included colours on the triangles, the meridians in the Kirby colour, the word is the
dimension of `D` to the number of tetrahedra times the sum of the networks of `C`. -/
theorem sum_qdim_mul_eval_word_map (f : M.Simplex 2 → SimpleClass C) :
    haveI := Canon.isFiniteSemisimpleSpherical_of_isFusionCategory k (C := C)
    ∑ g : M.Simplex 3 → SimpleClass D, (∏ τ, qdim k (g τ).rep) *
        endScalar k (X := 𝟙_ D)
          ((Canon.CraneYetter.word M
              (fun σ => (mapClass k F (f σ)).rep) (fun τ => (g τ).rep) :
            Canon.SlicedTangle D (NoCoupon D) [] []).eval
              (fun X => X) (noCouponMap fun X => X)) =
      sphericalDim k D ^ Fintype.card (M.Simplex 3) *
        ∑ p : ∀ τ, Fin (finrank k (UpSpace (fun b : SimpleClass C => b.rep) f τ)),
          ∏ ξ, networkValue k (fun b : SimpleClass C => b.rep) f
            (fun τ => finBasis k _ (p τ))
            (fun τ => Canon.pairingDualBasis (homTracePairing k _ _)
              (homTracePairing_flip_bijective k _ _) (finBasis k _) (p τ)) ξ := by
  have := Canon.isFiniteSemisimpleSpherical_of_isFusionCategory k (C := C)
  have := Canon.isFiniteSemisimpleSpherical_of_isFusionCategory k (C := D)
  let e : ∀ σ, F.obj (f σ).rep ≅
      (mapClass k F (f σ)).rep := fun σ =>
    (nonempty_rep_mapClass_iso k F (f σ)).some.symm
  let jD := fun σ => (mapClass k F (f σ)).rep
  let b : ∀ τ, Basis (Fin (finrank k (UpSpace (fun b : SimpleClass C => b.rep) f τ)))
      k (UpSpace (fun X : D => X) jD τ) := fun τ =>
    (finBasis k (UpSpace (fun b : SimpleClass C => b.rep) f τ)).map
      (copyEquiv k F (e _) (e _) (e _) (e _))
  refine (Canon.CraneYetter.sum_qdim_mul_eval_word (k := k) (noCouponMap fun X => X) M jD b).trans
    (congrArg (_ * ·) (Finset.sum_congr rfl fun p _ => ?_))
  refine (Canon.CraneYetter.endScalar_blocks_closeRow (fun X => X) _ M _ _ _
    (Canon.CraneYetter.endScalar_block_closeRow (fun X => X) _ M _ _ _) _).trans
    ((Finset.prod_map_toList _ _).trans (Finset.prod_congr rfl fun ξ _ => ?_))
  refine Eq.trans ?_ (networkValue_copyEquiv F hF e
    (fun τ => finBasis k _ (p τ))
    (fun τ => Canon.pairingDualBasis (homTracePairing k _ _)
      (homTracePairing_flip_bijective k _ _) (finBasis k _) (p τ)) ξ)
  exact congrArg (fun T => networkValue k (fun X : D => X) jD
      (fun τ => b τ (p τ)) T ξ)
    (funext fun τ => pairingDualBasis_copyEquiv F hF (e _) (e _) (e _) (e _) _ (p τ))

omit [IsAlgClosed k] in
include hF in
open Classical in
/-- **The weighted sum of the word**: dimensions on the meridians, the image of the Kirby colour
on the triangles. -/
theorem weightedSum_word {m : ℕ} {ec : M.Simplex 2 → Fin m} {dc : M.Simplex 3 → Fin m}
    (hbij : Function.Bijective (Sum.elim ec dc)) {w : SimpleClass D → k}
    (hw : ∀ a, w a = ∑ b : SimpleClass C,
      if mapClass k F b = a then qdim k b.rep else 0)
    {W : Fin m → SimpleClass D → k} (hW₁ : ∀ σ, W (ec σ) = w)
    (hW₂ : ∀ τ, W (dc τ) = fun a => qdim k a.rep) :
    weightedSum W
        (Canon.CraneYetter.word M ec dc : Canon.SlicedTangle (Fin m) (NoCoupon (Fin m)) [] []) =
      sphericalDim k D ^ Fintype.card (M.Simplex 3) *
        sphericalDim k C ^
          ((Fintype.card (M.Simplex 1) : ℤ) - Fintype.card (M.Simplex 0)) *
        craneYetterInvariant k C M := by
  have := Canon.isFiniteSemisimpleSpherical_of_isFusionCategory k (C := C)
  let E := Equiv.ofBijective _ hbij
  let Φ : ((M.Simplex 2 → SimpleClass D) ×
      (M.Simplex 3 → SimpleClass D)) ≃ (Fin m → SimpleClass D) :=
    (Equiv.sumArrowEquivProdArrow _ _ _).symm.trans (E.arrowCongr (Equiv.refl _))
  have hΦ₁ : ∀ j g e, Φ (j, g) (ec e) = j e := fun j g e => by
    have : E.symm (ec e) = Sum.inl e := E.symm_apply_eq.2 rfl
    simp [Φ, Equiv.sumArrowEquivProdArrow, this]
  have hΦ₂ : ∀ j g s, Φ (j, g) (dc s) = g s := fun j g s => by
    have : E.symm (dc s) = Sum.inr s := E.symm_apply_eq.2 rfl
    simp [Φ, Equiv.sumArrowEquivProdArrow, this]
  have key : ∀ j g, (∏ i, W i (Φ (j, g) i)) *
      endScalar k (X := 𝟙_ D)
        ((Canon.CraneYetter.word M ec dc : Canon.SlicedTangle (Fin m) (NoCoupon (Fin m)) [] []).eval
          (fun i => (Φ (j, g) i).rep) (noCouponMap fun i => (Φ (j, g) i).rep)) =
      (∏ e, w (j e)) * ((∏ s, qdim k (g s).rep) *
        endScalar k (X := 𝟙_ D)
          ((Canon.CraneYetter.word M (fun e => (j e).rep) (fun s => (g s).rep) :
            Canon.SlicedTangle D (NoCoupon D) [] []).eval
              (fun X => X) (noCouponMap fun X => X))) := by
    intro j g
    rw [← mul_assoc]
    refine congrArg₂ (· * ·) ?_ (congrArg (endScalar k (X := 𝟙_ D)) ?_)
    · rw [← Fintype.prod_equiv E (fun x => W (E x) (Φ (j, g) (E x))) _ fun x => rfl,
        Fintype.prod_sum_type]
      simp [E, hΦ₁, hΦ₂, hW₁, hW₂]
    · refine (Canon.SlicedTangle.eval_colourStrands (fun i => (Φ (j, g) i).rep) (fun X => X)
        _).symm.trans ?_
      rw [Canon.CraneYetter.colourStrands_word]
      simp only [Function.comp_def, hΦ₁, hΦ₂]
  rw [weightedSum]
  refine (Finset.sum_congr (s₂ := (Finset.univ : Finset (Fin m → SimpleClass D)))
    (Finset.ext fun _ => iff_of_true (@Finset.mem_univ _ (_) _) (Finset.mem_univ _))
    fun _ _ => rfl).trans ((Equiv.sum_comp Φ fun f => (∏ i, W i (f i)) *
      endScalar k (X := 𝟙_ D)
        ((Canon.CraneYetter.word M ec dc : Canon.SlicedTangle (Fin m) (NoCoupon (Fin m)) [] []).eval
          (fun i => (f i).rep) (noCouponMap fun i => (f i).rep))).symm.trans ?_)
  rw [Fintype.sum_prod_type]
  simp only [key, ← Finset.mul_sum, hw]
  rw [sum_prod_imageWeight_mul (mapClass k F) fun b => qdim k b.rep]
  simp only [Function.comp_apply]
  have hN : familyDimension k (fun s : SimpleClass C => s.rep) =
      sphericalDim k C := by
    simp only [familyDimension, sphericalDim]
    exact Finset.sum_congr (by ext; simp) fun _ _ => rfl
  have hCY : craneYetterInvariant k C M =
      craneYetterSum k (fun s : SimpleClass C => s.rep) M
        (fun _ _ _ => finBasis k _) := by
    simp only [craneYetterInvariant, craneYetterSum, colouringWeight, familyDimension]
    congr!
  rw [hCY, craneYetterSum_eq_sum_networkValue (Canon.isCompleteSimpleFamily_rep k) _
    fun f τ => finBasis k (UpSpace (fun s : SimpleClass C => s.rep) f τ),
    Finset.mul_sum]
  refine Finset.sum_congr (Finset.ext fun _ => iff_of_true (Finset.mem_univ _)
    (Finset.mem_univ _)) fun f _ => ?_
  refine (congrArg (_ * ·)
    (sum_qdim_mul_eval_word_map F hF M f)).trans ?_
  rw [hN, ← mul_assoc (sphericalDim k D ^ _ * _),
    ← mul_assoc (sphericalDim k D ^ _ * _)]
  rw [mul_assoc (sphericalDim k D ^ _) (sphericalDim k C ^ _)
    (sphericalDim k C ^ _), ← zpow_add₀ (NeZero.ne _)]
  rw [sub_add_sub_cancel, sub_self, zpow_zero]
  ring

omit [IsAlgClosed k] in
open Classical in
include hF in
/-- **The rings in the Kirby colour beside the strands of the word**, for a weight equal to the
image of the Kirby colour. -/
theorem pairSum_word {u : SimpleClass D → k}
    (hu : ∀ a, u a = ∑ b : SimpleClass C, if mapClass k F b = a then qdim k b.rep else 0)
    {G K : SpatialFramedLink} (h : K.IsApart G) (eK : M.Simplex 2 ≃ Fin K.numComponents)
    (eF : M.Simplex 3 ≃ Fin G.numComponents)
    (hd : Canon.SlicedTangle.IsNumberedDiagram (F := K.join G h)
      (Canon.CraneYetter.word M (fun σ => Fin.castAdd G.numComponents (eK σ))
        (fun τ => Fin.natAdd K.numComponents (eF τ)))) :
    pairSum k G K (fun _ => u) =
      sphericalDim k D ^ Fintype.card (M.Simplex 3) *
        sphericalDim k C ^ ((Fintype.card (M.Simplex 1) : ℤ) - Fintype.card (M.Simplex 0)) *
        craneYetterInvariant k C M := by
  let ec := fun σ => Fin.castAdd G.numComponents (eK σ)
  let dc := fun τ => Fin.natAdd K.numComponents (eF τ)
  have hbij : Function.Bijective (Sum.elim ec dc) := by
    have he : Sum.elim ec dc = (eK.sumCongr eF).trans finSumFinEquiv := by
      funext x
      rcases x with σ | τ <;> rfl
    rw [he]
    exact Equiv.bijective _
  exact (pairSum_eq_weightedSum _ h hd).trans (weightedSum_word F hF M hbij (w := u) hu
    (fun σ => Fin.append_left _ _ _) (fun τ => Fin.append_right _ _ _))

end HandleCalculus.Inclusion

end
