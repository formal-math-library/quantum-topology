/-
The tensorator on the state-sum system of pieces.
-/
import Canon.Lemmas.Bordism.Oriented.TensorCoherence
import Canon.TuraevViro.ExtendedTheory.Proofs.Pieces.GluedIdentity
import Canon.TuraevViro.ExtendedTheory.Proofs.Pieces.GluedTensorValue
import Canon.TuraevViro.ExtendedTheory.Proofs.Pieces.StateSumAction

/-!
# The tensorator acts as interchange of gluing and union

Two composites side by side with cylinders at their seams are carried to the composite of the two
unions by the interchange isomorphism, and absorbing the cylinder over the union there is
absorbing the two cylinders.  So in a system of chosen pieces the tensorator carries the glued
states of two unions to the union of the two glued states.

## Main results

* `ofDiffeo_interchange_seam`: **the tensorator past the seams is the union of the seams.**
* `PieceChoice.tensorator_system`: **the tensorator in the system of pieces.**
-/

universe w v u

open Function CategoryTheory Bicategory MonoidalCategory TensorCat BordismB DefectTQFT TuraevViro
open TuraevViro.Excision
open BordismPresentation.Surfaces (circles)
open BordismPresentation.Generation (valueBordism)
open scoped TensorProduct

noncomputable section

namespace ShortProofs.TuraevViroExtended.Pieces

open TwoBordism (Class)

section Diffeos

variable {L L' M M' N N' : BordismB.ClosedOrientedManifold 1}

/-- Gluings of two successive isomorphisms with one bordism. -/
theorem glueDiffeo_trans_refl {f f' f'' : BordismB L M} (g : BordismB M N)
    (p : CollarDiffeo f f') (q : CollarDiffeo f' f'') :
    (glueDiffeo p (CollarDiffeo.refl g)).trans (glueDiffeo q (CollarDiffeo.refl g)) =
      glueDiffeo (p.trans q) (CollarDiffeo.refl g) :=
  CollarDiffeo.ext fun x => by
    rcases glue_cases f g x with ⟨w, rfl⟩ | ⟨w, rfl⟩ <;>
      simp only [CollarDiffeo.trans_apply, glueDiffeo_glueL, glueDiffeo_glueR,
        CollarDiffeo.refl_apply]

/-- Regrouping gluings of unions is natural in the first bordisms. -/
theorem sumGlueDiffeo_natural {f f₂ : BordismB L M} {f' f₂' : BordismB L' M'} (g : BordismB M N)
    (g' : BordismB M' N') (p : CollarDiffeo f f₂) (p' : CollarDiffeo f' f₂') :
    (sumGlueDiffeo f f' g g').symm.trans
        ((glueDiffeo (p.sum p') (CollarDiffeo.refl (g.sum g'))).trans
          (sumGlueDiffeo f₂ f₂' g g')) =
      (glueDiffeo p (CollarDiffeo.refl g)).sum (glueDiffeo p' (CollarDiffeo.refl g')) :=
  CollarDiffeo.ext fun x => by
    obtain ⟨y, rfl⟩ : ∃ y, sumGlueDiffeo f f' g g' y = x :=
      CollarDiffeo.toDiffeomorph _ |>.surjective x
    simp only [CollarDiffeo.trans_apply, CollarDiffeo.symm_apply_apply]
    rcases glue_cases (f.sum f') (g.sum g') y with ⟨w, rfl⟩ | ⟨w, rfl⟩
    · refine ((congrArg _ (glueDiffeo_glueL _ _ w)).trans (sumGlueDiffeo_glueL _ _ _ _ _)).trans
        (Eq.trans ?_ (congrArg _ (sumGlueDiffeo_glueL f f' g g' w)).symm)
      rcases w with w | w
      · exact congrArg Sum.inl (glueDiffeo_glueL p (CollarDiffeo.refl g) w).symm
      · exact congrArg Sum.inr (glueDiffeo_glueL p' (CollarDiffeo.refl g') w).symm
    · refine ((congrArg _ (glueDiffeo_glueR _ _ w)).trans (sumGlueDiffeo_glueR _ _ _ _ _)).trans
        (Eq.trans ?_ (congrArg _ (sumGlueDiffeo_glueR f f' g g' w)).symm)
      rcases w with w | w
      · exact congrArg Sum.inl (glueDiffeo_glueR p (CollarDiffeo.refl g) w).symm
      · exact congrArg Sum.inr (glueDiffeo_glueR p' (CollarDiffeo.refl g') w).symm

/-- Squeezing the cylinders of two bordisms side by side is squeezing the cylinder of the
union. -/
theorem ofDiffeo_squeeze_sum (f : BordismB L M) (f' : BordismB L' M')
    {q : CollarDiffeo (glue f (cylinder M)) f} {q' : CollarDiffeo (glue f' (cylinder M')) f'}
    {q'' : CollarDiffeo (glue (f.sum f') (cylinder (M.sum M'))) (f.sum f')}
    (h : Class.ofDiffeo q = Class.ofDiffeo (rightUnitDiffeo f 1 one_pos))
    (h' : Class.ofDiffeo q' = Class.ofDiffeo (rightUnitDiffeo f' 1 one_pos))
    (h'' : Class.ofDiffeo q'' = Class.ofDiffeo (rightUnitDiffeo (f.sum f') 1 one_pos)) :
    Class.ofDiffeo (((sumGlueDiffeo f f' (cylinder M) (cylinder M')).symm.trans
        (glueDiffeo (CollarDiffeo.refl (f.sum f')) (cylinderSumIso M M'))).trans q'') =
      Class.ofDiffeo (q.sum q') := by
  rw [← Class.vcomp_ofDiffeo, ← Class.vcomp_ofDiffeo, ← Class.sum_ofDiffeo, h, h', h'',
    sum_rightUnitDiffeo, ← Class.hglue_ofDiffeo, Class.ofDiffeo_refl, Class.vcomp_assoc]

/-- **The interchange, the squeeze of the cylinder over the union and the regrouping are the
union of the two squeezes.** -/
theorem ofDiffeo_interchange_seam (f : BordismB L M) (f' : BordismB L' M') (g : BordismB M N)
    (g' : BordismB M' N') {q : CollarDiffeo (glue f (cylinder M)) f}
    {q' : CollarDiffeo (glue f' (cylinder M')) f'}
    {q'' : CollarDiffeo (glue (f.sum f') (cylinder (M.sum M'))) (f.sum f')}
    (h : Class.ofDiffeo q = Class.ofDiffeo (rightUnitDiffeo f 1 one_pos))
    (h' : Class.ofDiffeo q' = Class.ofDiffeo (rightUnitDiffeo f' 1 one_pos))
    (h'' : Class.ofDiffeo q'' = Class.ofDiffeo (rightUnitDiffeo (f.sum f') 1 one_pos)) :
    Class.ofDiffeo ((interchangeDiffeo f f' g g').trans
        ((glueDiffeo q'' (CollarDiffeo.refl (g.sum g'))).trans (sumGlueDiffeo f f' g g'))) =
      Class.ofDiffeo
        ((glueDiffeo q (CollarDiffeo.refl g)).sum (glueDiffeo q' (CollarDiffeo.refl g'))) := by
  have e : (interchangeDiffeo f f' g g').trans
      ((glueDiffeo q'' (CollarDiffeo.refl (g.sum g'))).trans (sumGlueDiffeo f f' g g')) =
      (sumGlueDiffeo (glue f (cylinder M)) (glue f' (cylinder M')) g g').symm.trans
        ((glueDiffeo (((sumGlueDiffeo f f' (cylinder M) (cylinder M')).symm.trans
            (glueDiffeo (CollarDiffeo.refl (f.sum f')) (cylinderSumIso M M'))).trans q'')
          (CollarDiffeo.refl (g.sum g'))).trans (sumGlueDiffeo f f' g g')) := by
    rw [← glueDiffeo_trans_refl]
    exact CollarDiffeo.ext fun x => rfl
  rw [e, ← sumGlueDiffeo_natural g g' q q', ← Class.vcomp_ofDiffeo, ← Class.vcomp_ofDiffeo,
    ← Class.vcomp_ofDiffeo _ (CollarDiffeo.trans _ _), ← Class.vcomp_ofDiffeo]
  refine congrArg (Class.vcomp _) (congrArg (Class.vcomp · _) ?_)
  rw [← Class.hglue_ofDiffeo, ← Class.hglue_ofDiffeo, ofDiffeo_squeeze_sum f f' h h' h'']

end Diffeos

attribute [local instance] TensorCat.centerPreadditive TensorCat.centerLinear

variable {k : Type w} [Field k] [IsAlgClosed k] {C : Type u} [Category.{v} C] [Preadditive C]
  [Linear k C] [MonoidalCategory C] [MonoidalPreadditive C] [MonoidalLinear k C] [RigidCategory C]
  [PivotalCategoryB C] [IsSpherical C] [IsFusion k C]
  {r : {r : TensorCat.SimpleClass C → k // (∀ i, r i ^ 2 • 𝟙 (𝟙_ C) = PivotalCategoryB.dim i.out) ∧
    (∀ i, r (TensorCat.SimpleClass.dual k i) = r i) ∧ r (TensorCat.SimpleClass.unit k C) = 1}}
  (D : {D : k // TensorCat.IsGlobalDimension k C D}) (hD₀ : D.1 ≠ 0)

/-- Equal maps at equal arguments have equal values. -/
theorem apply_congr {F α β : Type*} [FunLike F α β] {f f' : F} (h : f = f') {x x' : α}
    (hx : x = x') : f x = f' x' :=
  congrArg₂ (fun g y => g y) h hx

omit [IsAlgClosed k] in
/-- Equal pairs of vectors have equal tensor products. -/
theorem tmul_congr {V W : Type*} [AddCommGroup V] [AddCommGroup W] [Module k V] [Module k W]
    {x x' : V} {y y' : W} (hx : x = x') (hy : y = y') : x ⊗ₜ[k] y = x' ⊗ₜ[k] y' :=
  congrArg₂ _ hx hy

namespace Piece

variable {L M N : BordismB.ClosedOrientedManifold 1} {A : MarkedCurve L} {B : MarkedCurve M}
  {E : MarkedCurve N}

variable {f : BordismB L M} {g : BordismB M N}

include hD₀ in
/-- Two successive identities act as one. -/
theorem value_id_trans {P Q R : Piece A B f} {Y : B.Letter → Center C} {X : A.Letter → Center C}
    {x : P.space k ⟨r.1, r.2.1⟩ Y X} {y : Q.space k ⟨r.1, r.2.1⟩ Y X}
    {z : R.space k ⟨r.1, r.2.1⟩ Y X} (h₁ : P.value k r D Q Y X (Class.id f) x = y)
    (h₂ : Q.value k r D R Y X (Class.id f) y = z) :
    z = P.value k r D R Y X (Class.ofDiffeo (CollarDiffeo.refl f)) x := by
  subst h₁ h₂
  rw [← Class.ofDiffeo_refl, value_comp k r D P Q R Y X hD₀,
    show (CollarDiffeo.refl f).trans (CollarDiffeo.refl f) = CollarDiffeo.refl f from
      CollarDiffeo.ext fun _ => rfl]

/-- A glued equation at equal colours. -/
theorem glue_eq_of_colours {h : BordismB L N} {t x : BordismB L N}
    {U Ps : Piece A B f} {W Pt : Piece B E g} {R : Piece A E h} {T : Piece A E t}
    {XU XT : Piece A E x} (G : Glued.{0} k ⟨r.1, r.2.1⟩ Ps Pt R) (cP : Class f f) (cQ : Class g g)
    (c₁ : Class h t) (c₂ : Class t x) (cX : Class x x) {Y Y₂ : E.Letter → Center C}
    {z' z₂' z z₂ : B.Letter → Center C} {X X₂ : A.Letter → Center C}
    {π : ∀ b, z' b ⊗ z b ⟶ 𝟙_ (Center C)} {π₂ : ∀ b, z₂' b ⊗ z₂ b ⟶ 𝟙_ (Center C)}
    {a : U.space k ⟨r.1, r.2.1⟩ z X} {b : W.space k ⟨r.1, r.2.1⟩ Y z'}
    {u : XU.space k ⟨r.1, r.2.1⟩ Y X}
    (e : T.value k r D XT Y X c₂ (R.value k r D T Y X c₁ (G.glue Y z' z X π
      (U.value k r D Ps z X cP a) (W.value k r D Pt Y z' cQ b))) = XU.value k r D XT Y X cX u)
    (hY : Y = Y₂) (hz' : z' = z₂') (hz : z = z₂) (hX : X = X₂) (hπ : ∀ b, π b ≍ π₂ b) :
    T.value k r D XT Y₂ X₂ c₂ (R.value k r D T Y₂ X₂ c₁ (G.glue Y₂ z₂' z₂ X₂ π₂
      (U.value k r D Ps z₂ X₂ cP
        (rangeCast k U.surface.closure ⟨r.1, r.2.1⟩ (congrArg₂ Sum.elim hz hX) a))
      (W.value k r D Pt Y₂ z₂' cQ
        (rangeCast k W.surface.closure ⟨r.1, r.2.1⟩ (congrArg₂ Sum.elim hY hz') b)))) =
      XU.value k r D XT Y₂ X₂ cX
        (rangeCast k XU.surface.closure ⟨r.1, r.2.1⟩ (congrArg₂ Sum.elim hY hX) u) := by
  subst hY hz' hz hX
  have hp : π = π₂ := funext fun b => eq_of_heq (hπ b)
  subst hp
  exact e

include hD₀ in
/-- **Both glued pieces triangulated anew**: the identity carries a glued state to the glued state
of the two carried factors. -/
theorem IsPrismPiece.value_glue_both {P P' : Piece A B f} {Q Q' : Piece B E g}
    {R R' : Piece A E (BordismB.glue (BordismB.glue f (BordismB.cylinder M)) g)}
    {gA : Fin P.T.numVertices → Fin R.T.numVertices}
    {gR : Fin Q.T.numVertices → Fin R.T.numVertices}
    {gA' : Fin P'.T.numVertices → Fin R'.T.numVertices}
    {gR' : Fin Q'.T.numVertices → Fin R'.T.numVertices}
    (hR : IsPrismPiece R P Q (glueL _ _ ∘ glueL _ _) (glueR _ _)
      (glueL _ _ ∘ glueR _ (BordismB.cylinder M)) gA gR)
    (hR' : IsPrismPiece R' P' Q' (glueL _ _ ∘ glueL _ _) (glueR _ _)
      (glueL _ _ ∘ glueR _ (BordismB.cylinder M)) gA' gR')
    (Y : E.Letter → Center C) (z' z : B.Letter → Center C) (X : A.Letter → Center C)
    (π : ∀ b, z' b ⊗ z b ⟶ 𝟙_ (Center C)) (x : P.space k ⟨r.1, r.2.1⟩ z X)
    (w : Q.space k ⟨r.1, r.2.1⟩ Y z') {c : Class f f} {d : Class g g}
    (hc : c = Class.id f) (hd : d = Class.id g) :
    (hR'.glued.{0} (isGluing_glueL_glueR _ _) (isGluing_glueL_glueR _ _) rfl k ⟨r.1, r.2.1⟩
        r.2.2.1).glue Y z' z X π
        (P.value k r D P' z X c x) (Q.value k r D Q' Y z' d w) =
      R.value k r D R' Y X (Class.ofDiffeo (CollarDiffeo.refl _))
        ((hR.glued.{0} (isGluing_glueL_glueR _ _) (isGluing_glueL_glueR _ _) rfl k ⟨r.1, r.2.1⟩
          r.2.2.1).glue Y z' z X π x w) := by
  obtain ⟨R₂, GA, GR, h₂⟩ := exists_isPrismPiece (isGluing_glueL_glueR _ _)
    (isGluing_glueL_glueR _ _) P' Q
  have s₁ := IsPrismPiece.value_glue_left.{0}
    (jT := glueL (BordismB.glue f (BordismB.cylinder M)) g ∘ glueR f (BordismB.cylinder M))
    k r D hD₀ (isGluing_glueL_glueR _ _)
    (isGluing_glueL_glueR _ _) rfl rfl Y z' z X π hR h₂ x w
  have s₂ := IsPrismPiece.value_glue_right.{0}
    (jT := glueL (BordismB.glue f (BordismB.cylinder M)) g ∘ glueR f (BordismB.cylinder M))
    k r D hD₀ (isGluing_glueL_glueR _ _)
    (isGluing_glueL_glueR _ _) rfl rfl Y z' z X π h₂ hR'
    (P.value k r D P' z X (Class.id f) x) w
  have s₃ := value_id_trans D hD₀ (P := R) (Q := R₂) (R := R') (Y := Y) (X := X) s₁ s₂
  subst hc hd
  exact s₃

variable {L' M' N' : BordismB.ClosedOrientedManifold 1} {A' : MarkedCurve L'}
  {B' : MarkedCurve M'} {E' : MarkedCurve N'} {f' : BordismB L' M'} {g' : BordismB M' N'}

include hD₀ in
/-- Three successive values as one, when two of them are known as a glued state. -/
theorem value_chain {f₁ f₂ f₃ f₄ : BordismB L M} {V : Piece A B f₁} {R₁ R : Piece A B f₂}
    {T : Piece A B f₃} {S : Piece A B f₄} {Y : B.Letter → Center C} {X : A.Letter → Center C}
    {p : CollarDiffeo f₁ f₂} {q : CollarDiffeo f₂ f₃} {e : CollarDiffeo f₃ f₄}
    {d : CollarDiffeo f₁ f₄}
    (h : Class.ofDiffeo (p.trans (q.trans e)) = Class.ofDiffeo d)
    {x : V.space k ⟨r.1, r.2.1⟩ Y X} {y : R₁.space k ⟨r.1, r.2.1⟩ Y X}
    {z : R.space k ⟨r.1, r.2.1⟩ Y X} (hy : V.value k r D R₁ Y X (Class.ofDiffeo p) x = y)
    (hz : z = R₁.value k r D R Y X (Class.ofDiffeo (CollarDiffeo.refl f₂)) y) :
    T.value k r D S Y X (Class.ofDiffeo e) (R.value k r D T Y X (Class.ofDiffeo q) z) =
      V.value k r D S Y X (Class.ofDiffeo d) x := by
  subst hy hz
  rw [value_comp k r D V R₁ R Y X hD₀, value_comp k r D V R T Y X hD₀,
    value_comp k r D V T S Y X hD₀, ← h]
  exact congrArg (fun d => V.value k r D S Y X (Class.ofDiffeo d) x)
    (CollarDiffeo.ext fun _ => rfl)

include hD₀ in
/-- An identity after a value. -/
theorem value_refl_after {f₁ f₂ : BordismB L M} {V : Piece A B f₁} {U U' : Piece A B f₂}
    {Y : B.Letter → Center C} {X : A.Letter → Center C} {d : CollarDiffeo f₁ f₂}
    {x : V.space k ⟨r.1, r.2.1⟩ Y X} {y : U.space k ⟨r.1, r.2.1⟩ Y X}
    (hy : V.value k r D U Y X (Class.ofDiffeo d) x = y) :
    U.value k r D U' Y X (Class.ofDiffeo (CollarDiffeo.refl f₂)) y =
      V.value k r D U' Y X (Class.ofDiffeo d) x := by
  subst hy
  rw [value_comp k r D V U U' Y X hD₀]
  exact congrArg (fun d => V.value k r D U' Y X (Class.ofDiffeo d) x)
    (CollarDiffeo.ext fun _ => rfl)

include hD₀ in
/-- Gluing two unions and regrouping, through a piece glued from the unions and a union of the
glued pieces. -/
theorem value_tensor_core {P : Piece A B f} {P' : Piece A' B' f'} {Q : Piece B E g}
    {Q' : Piece B' E' g'} {U Ps : Piece (A.sum A') (B.sum B') (f.sum f')}
    {W Pt : Piece (B.sum B') (E.sum E') (g.sum g')}
    {J : Piece A E (BordismB.glue (BordismB.glue f (BordismB.cylinder M)) g)}
    {J' : Piece A' E' (BordismB.glue (BordismB.glue f' (BordismB.cylinder M')) g')}
    {R : Piece (A.sum A') (E.sum E') (BordismB.glue (BordismB.glue (f.sum f')
      (BordismB.cylinder (M.sum M'))) (g.sum g'))}
    {gA : Fin P.T.numVertices → Fin J.T.numVertices}
    {gR : Fin Q.T.numVertices → Fin J.T.numVertices}
    {gA' : Fin P'.T.numVertices → Fin J'.T.numVertices}
    {gR' : Fin Q'.T.numVertices → Fin J'.T.numVertices}
    {GA : Fin Ps.T.numVertices → Fin R.T.numVertices}
    {GR : Fin Pt.T.numVertices → Fin R.T.numVertices}
    (hJ : IsPrismPiece J P Q (glueL _ _ ∘ glueL _ _) (glueR _ _)
      (glueL _ _ ∘ glueR _ (BordismB.cylinder M)) gA gR)
    (hJ' : IsPrismPiece J' P' Q' (glueL _ _ ∘ glueL _ _) (glueR _ _)
      (glueL _ _ ∘ glueR _ (BordismB.cylinder M')) gA' gR')
    (hR : IsPrismPiece R Ps Pt (glueL _ _ ∘ glueL _ _) (glueR _ _)
      (glueL _ _ ∘ glueR _ (BordismB.cylinder (M.sum M'))) GA GR)
    {i₁ : Fin P.surface.triangulation.numVertices → Fin U.surface.triangulation.numVertices}
    {i₂ : Fin P'.surface.triangulation.numVertices → Fin U.surface.triangulation.numVertices}
    {l₁ : Fin Q.surface.triangulation.numVertices → Fin W.surface.triangulation.numVertices}
    {l₂ : Fin Q'.surface.triangulation.numVertices → Fin W.surface.triangulation.numVertices}
    (hU : IsUnion U P P' i₁ i₂) (hW : IsUnion W Q Q' l₁ l₂)
    {t : BordismB (L.sum L') (N.sum N')} {x : BordismB L N} {x' : BordismB L' N'}
    {T : Piece (A.sum A') (E.sum E') t} {X₁ : Piece A E x} {X₁' : Piece A' E' x'}
    {XU : Piece (A.sum A') (E.sum E') (x.sum x')}
    {n₁ : Fin X₁.surface.triangulation.numVertices → Fin XU.surface.triangulation.numVertices}
    {n₂ : Fin X₁'.surface.triangulation.numVertices → Fin XU.surface.triangulation.numVertices}
    (hX : IsUnion XU X₁ X₁' n₁ n₂)
    {XT : Piece (A.sum A') (E.sum E') (x.sum x')}
    (q : CollarDiffeo (BordismB.glue (BordismB.glue f (BordismB.cylinder M)) g) x)
    (q' : CollarDiffeo (BordismB.glue (BordismB.glue f' (BordismB.cylinder M')) g') x')
    (q₀ : CollarDiffeo (BordismB.glue (BordismB.glue (f.sum f')
      (BordismB.cylinder (M.sum M'))) (g.sum g')) t) (e₀ : CollarDiffeo t (x.sum x'))
    (he : Class.ofDiffeo ((interchangeDiffeo f f' g g').trans (q₀.trans e₀)) =
      Class.ofDiffeo (q.sum q'))
    {R₁ : Piece (A.sum A') (E.sum E') (BordismB.glue (BordismB.glue (f.sum f')
      (BordismB.cylinder (M.sum M'))) (g.sum g'))}
    {GA₁ : Fin U.T.numVertices → Fin R₁.T.numVertices}
    {GR₁ : Fin W.T.numVertices → Fin R₁.T.numVertices}
    (h₁ : IsPrismPiece R₁ U W (glueL _ _ ∘ glueL _ _) (glueR _ _)
      (glueL _ _ ∘ glueR _ (BordismB.cylinder (M.sum M'))) GA₁ GR₁)
    {V : Piece (A.sum A') (E.sum E') ((BordismB.glue (BordismB.glue f (BordismB.cylinder M)) g).sum
      (BordismB.glue (BordismB.glue f' (BordismB.cylinder M')) g'))}
    {m₁ : Fin J.surface.triangulation.numVertices → Fin V.surface.triangulation.numVertices}
    {m₂ : Fin J'.surface.triangulation.numVertices → Fin V.surface.triangulation.numVertices}
    (hV : IsUnion V J J' m₁ m₂) (Y : E.Letter → Center C) (Y' : E'.Letter → Center C)
    (z' z : B.Letter → Center C) (w' w : B'.Letter → Center C) (X : A.Letter → Center C)
    (X' : A'.Letter → Center C) (π : ∀ b, z' b ⊗ z b ⟶ 𝟙_ (Center C))
    (π' : ∀ b, w' b ⊗ w b ⟶ 𝟙_ (Center C)) (a : P.space k ⟨r.1, r.2.1⟩ z X)
    (b : Q.space k ⟨r.1, r.2.1⟩ Y z') (a' : P'.space k ⟨r.1, r.2.1⟩ w X')
    (b' : Q'.space k ⟨r.1, r.2.1⟩ Y' w') :
    T.value k r D XT (Sum.elim Y Y') (Sum.elim X X') (Class.ofDiffeo e₀)
      (R.value k r D T (Sum.elim Y Y') (Sum.elim X X') (Class.ofDiffeo q₀)
        ((hR.glued.{0} (isGluing_glueL_glueR _ _) (isGluing_glueL_glueR _ _) rfl k ⟨r.1, r.2.1⟩
            r.2.2.1).glue (Sum.elim Y Y') (Sum.elim z' w') (Sum.elim z w) (Sum.elim X X')
          (pairUnion π π')
          (U.value k r D Ps (Sum.elim z w) (Sum.elim X X') (Class.ofDiffeo (CollarDiffeo.refl _))
            (hU.unionEquiv k ⟨r.1, r.2.1⟩ z w X X' (a ⊗ₜ a')))
          (W.value k r D Pt (Sum.elim Y Y') (Sum.elim z' w')
            (Class.ofDiffeo (CollarDiffeo.refl _))
            (hW.unionEquiv k ⟨r.1, r.2.1⟩ Y Y' z' w' (b ⊗ₜ b'))))) =
      XU.value k r D XT (Sum.elim Y Y') (Sum.elim X X') (Class.ofDiffeo (CollarDiffeo.refl _))
        (hX.unionEquiv k ⟨r.1, r.2.1⟩ Y Y' X X'
          (J.value k r D X₁ Y X (Class.ofDiffeo q)
              ((hJ.glued.{0} (isGluing_glueL_glueR _ _) (isGluing_glueL_glueR _ _) rfl k
                ⟨r.1, r.2.1⟩ r.2.2.1).glue Y z' z X π a b) ⊗ₜ
            J'.value k r D X₁' Y' X' (Class.ofDiffeo q')
              ((hJ'.glued.{0} (isGluing_glueL_glueR _ _) (isGluing_glueL_glueR _ _) rfl k
                ⟨r.1, r.2.1⟩ r.2.2.1).glue Y' w' w X' π' a' b'))) :=
  (value_chain D hD₀ he
    (hJ.value_interchange_glue.{0} k hJ' h₁ hU hW hV r D hD₀ Y Y' z' z w' w X X' π π' a b a' b')
    (IsPrismPiece.value_glue_both D hD₀ h₁ hR _ _ _ _ _ _ _ (Class.ofDiffeo_refl _)
      (Class.ofDiffeo_refl _))).trans
    (value_refl_after D hD₀ (IsUnion.value_sum k r D hD₀ hV hX q q' Y Y' X X' _ _)).symm

include hD₀ in
/-- **Gluing two unions and regrouping**: when regrouping past the seam is the union of two
seams, it carries glued unions to unions of glued states. -/
theorem value_tensor_glue {P : Piece A B f} {P' : Piece A' B' f'} {Q : Piece B E g}
    {Q' : Piece B' E' g'} {U Ps : Piece (A.sum A') (B.sum B') (f.sum f')}
    {W Pt : Piece (B.sum B') (E.sum E') (g.sum g')}
    {J : Piece A E (BordismB.glue (BordismB.glue f (BordismB.cylinder M)) g)}
    {J' : Piece A' E' (BordismB.glue (BordismB.glue f' (BordismB.cylinder M')) g')}
    {R : Piece (A.sum A') (E.sum E') (BordismB.glue (BordismB.glue (f.sum f')
      (BordismB.cylinder (M.sum M'))) (g.sum g'))}
    {gA : Fin P.T.numVertices → Fin J.T.numVertices}
    {gR : Fin Q.T.numVertices → Fin J.T.numVertices}
    {gA' : Fin P'.T.numVertices → Fin J'.T.numVertices}
    {gR' : Fin Q'.T.numVertices → Fin J'.T.numVertices}
    {GA : Fin Ps.T.numVertices → Fin R.T.numVertices}
    {GR : Fin Pt.T.numVertices → Fin R.T.numVertices}
    (hJ : IsPrismPiece J P Q (glueL _ _ ∘ glueL _ _) (glueR _ _)
      (glueL _ _ ∘ glueR _ (BordismB.cylinder M)) gA gR)
    (hJ' : IsPrismPiece J' P' Q' (glueL _ _ ∘ glueL _ _) (glueR _ _)
      (glueL _ _ ∘ glueR _ (BordismB.cylinder M')) gA' gR')
    (hR : IsPrismPiece R Ps Pt (glueL _ _ ∘ glueL _ _) (glueR _ _)
      (glueL _ _ ∘ glueR _ (BordismB.cylinder (M.sum M'))) GA GR)
    {i₁ : Fin P.surface.triangulation.numVertices → Fin U.surface.triangulation.numVertices}
    {i₂ : Fin P'.surface.triangulation.numVertices → Fin U.surface.triangulation.numVertices}
    {l₁ : Fin Q.surface.triangulation.numVertices → Fin W.surface.triangulation.numVertices}
    {l₂ : Fin Q'.surface.triangulation.numVertices → Fin W.surface.triangulation.numVertices}
    (hU : IsUnion U P P' i₁ i₂) (hW : IsUnion W Q Q' l₁ l₂)
    {t : BordismB (L.sum L') (N.sum N')} {x : BordismB L N} {x' : BordismB L' N'}
    {T : Piece (A.sum A') (E.sum E') t} {X₁ : Piece A E x} {X₁' : Piece A' E' x'}
    {XU : Piece (A.sum A') (E.sum E') (x.sum x')}
    {n₁ : Fin X₁.surface.triangulation.numVertices → Fin XU.surface.triangulation.numVertices}
    {n₂ : Fin X₁'.surface.triangulation.numVertices → Fin XU.surface.triangulation.numVertices}
    (hX : IsUnion XU X₁ X₁' n₁ n₂)
    {XT : Piece (A.sum A') (E.sum E') (x.sum x')}
    (q : CollarDiffeo (BordismB.glue (BordismB.glue f (BordismB.cylinder M)) g) x)
    (q' : CollarDiffeo (BordismB.glue (BordismB.glue f' (BordismB.cylinder M')) g') x')
    (q₀ : CollarDiffeo (BordismB.glue (BordismB.glue (f.sum f')
      (BordismB.cylinder (M.sum M'))) (g.sum g')) t) (e₀ : CollarDiffeo t (x.sum x'))
    (he : Class.ofDiffeo ((interchangeDiffeo f f' g g').trans (q₀.trans e₀)) =
      Class.ofDiffeo (q.sum q'))
    {Y : E.Letter → Center C} {Y' : E'.Letter → Center C} {z' z : B.Letter → Center C}
    {w' w : B'.Letter → Center C} {X : A.Letter → Center C} {X' : A'.Letter → Center C}
    {Y₂ : (E.sum E').Letter → Center C} {z₂' z₂ : (B.sum B').Letter → Center C}
    {X₂ : (A.sum A').Letter → Center C} (hY : Sum.elim Y Y' = Y₂) (hz' : Sum.elim z' w' = z₂')
    (hz : Sum.elim z w = z₂) (hX₂ : Sum.elim X X' = X₂)
    {π : ∀ b, z' b ⊗ z b ⟶ 𝟙_ (Center C)} {π' : ∀ b, w' b ⊗ w b ⟶ 𝟙_ (Center C)}
    {π₂ : ∀ b, z₂' b ⊗ z₂ b ⟶ 𝟙_ (Center C)} (hπ : ∀ b, pairUnion π π' b ≍ π₂ b)
    (a : P.space k ⟨r.1, r.2.1⟩ z X) (b : Q.space k ⟨r.1, r.2.1⟩ Y z')
    (a' : P'.space k ⟨r.1, r.2.1⟩ w X') (b' : Q'.space k ⟨r.1, r.2.1⟩ Y' w') :
    T.value k r D XT Y₂ X₂ (Class.ofDiffeo e₀) (R.value k r D T Y₂ X₂ (Class.ofDiffeo q₀)
      ((hR.glued.{0} (isGluing_glueL_glueR _ _) (isGluing_glueL_glueR _ _) rfl k ⟨r.1, r.2.1⟩
          r.2.2.1).glue Y₂ z₂' z₂ X₂ π₂
        (U.value k r D Ps z₂ X₂ (Class.ofDiffeo (CollarDiffeo.refl _))
          (rangeCast k U.surface.closure ⟨r.1, r.2.1⟩ (congrArg₂ Sum.elim hz hX₂)
            (hU.unionEquiv k ⟨r.1, r.2.1⟩ z w X X' (a ⊗ₜ a'))))
        (W.value k r D Pt Y₂ z₂' (Class.ofDiffeo (CollarDiffeo.refl _))
          (rangeCast k W.surface.closure ⟨r.1, r.2.1⟩ (congrArg₂ Sum.elim hY hz')
            (hW.unionEquiv k ⟨r.1, r.2.1⟩ Y Y' z' w' (b ⊗ₜ b')))))) =
      XU.value k r D XT Y₂ X₂ (Class.ofDiffeo (CollarDiffeo.refl _))
        (rangeCast k XU.surface.closure ⟨r.1, r.2.1⟩ (congrArg₂ Sum.elim hY hX₂)
          (hX.unionEquiv k ⟨r.1, r.2.1⟩ Y Y' X X'
            (J.value k r D X₁ Y X (Class.ofDiffeo q)
                ((hJ.glued.{0} (isGluing_glueL_glueR _ _) (isGluing_glueL_glueR _ _) rfl k
                  ⟨r.1, r.2.1⟩ r.2.2.1).glue Y z' z X π a b) ⊗ₜ
              J'.value k r D X₁' Y' X' (Class.ofDiffeo q')
                ((hJ'.glued.{0} (isGluing_glueL_glueR _ _) (isGluing_glueL_glueR _ _) rfl k
                  ⟨r.1, r.2.1⟩ r.2.2.1).glue Y' w' w X' π' a' b')))) := by
  refine (exists_isPrismPiece (isGluing_glueL_glueR _ _) (isGluing_glueL_glueR _ _) U W).elim
    fun R₁ h => h.elim fun GA₁ h => h.elim fun GR₁ h₁ => ?_
  refine (exists_isUnion J J').elim fun V h => h.elim fun m₁ h => h.elim fun m₂ hV => ?_
  exact glue_eq_of_colours D _ _ _ _ _ _
    (value_tensor_core D hD₀ hJ hJ' hR hU hW hX q q' q₀ e₀ he h₁ hV Y Y' z' z w' w X X' π π'
      a b a' b') hY hz' hz hX₂ hπ

end Piece

variable {G₁ : FreeMonoidalCategory PUnit.{1} → FreeMonoidalCategory PUnit.{1} → Type}
  {m : ∀ {a b : FreeMonoidalCategory PUnit.{1}}, G₁ a b →
    ((BordismBicat 1).evalWord (fun _ : PUnit.{1} => circle) a ⟶
      (BordismBicat 1).evalWord (fun _ : PUnit.{1} => circle) b)}
  {G₂ : ∀ {a b : FreeMonoidalCategory PUnit.{1}}, BinarySentence G₁ a b →
    BinarySentence G₁ a b → Type}
  (t₂ : ∀ {a b : FreeMonoidalCategory PUnit.{1}} {f g : BinarySentence G₁ a b}, G₂ f g →
    ((BordismBicat 1).evalSentence (fun _ : PUnit.{1} => circle) m f ⟶
      (BordismBicat 1).evalSentence (fun _ : PUnit.{1} => circle) m g))
  {A₀ : MarkedCurve circle} [Unique A₀.Letter] {κ : CircleColours k C}
  (P : PieceChoice A₀ m r κ)

namespace PieceChoice

variable {a b c a' b' c' : FreeMonoidalCategory PUnit.{1}}

omit [Unique A₀.Letter] in
/-- The union of two vectors of chosen pieces. -/
theorem unionEquiv_apply (s : BinarySentence G₁ a b) (t : BinarySentence G₁ a' b')
    (X : WordColour κ.Colour a) (Y : WordColour κ.Colour b) (X' : WordColour κ.Colour a')
    (Y' : WordColour κ.Colour b') (v : colourSpace r κ (P.piece s) X Y)
    (w : colourSpace r κ (P.piece t) X' Y') {v₁ : colourSpace r κ (P.piece s) X Y}
    {w₁ : colourSpace r κ (P.piece t) X' Y'} (hv : v = v₁) (hw : w = w₁) :
    P.unionEquiv D hD₀ s t X Y X' Y' (v ⊗ₜ w) =
      (P.united s t).value k r D (P.piece (s.tensor t)) _ _ (Class.ofDiffeo (CollarDiffeo.refl _))
        (Piece.rangeCast k (P.united s t).surface.closure ⟨r.1, r.2.1⟩
          (congrArg₂ Sum.elim (comp_letterColour_tensor κ.obj Y Y')
            (comp_letterColour_tensor κ.dual X X'))
          ((P.isUnion s t).unionEquiv k ⟨r.1, r.2.1⟩ _ _ _ _ (v₁ ⊗ₜ w₁))) := by
  subst hv hw
  rfl

omit [Unique A₀.Letter] in
/-- The gluing of two chosen pieces is a prism gluing read on the piece of the composite. -/
theorem glue_apply (t : BinarySentence G₁ b c) (s : BinarySentence G₁ a b)
    (X : WordColour κ.Colour a) (z : WordColour κ.Colour b) (Y : WordColour κ.Colour c)
    (v : colourSpace r κ (P.piece s) X z) (w : colourSpace r κ (P.piece t) z Y)
    {G : Glued.{0} k ⟨r.1, r.2.1⟩ (P.piece s) (P.piece t) (P.joined t s)}
    (hG : P.glued t s = G) {v₁ : colourSpace r κ (P.piece s) X z}
    {w₁ : colourSpace r κ (P.piece t) z Y} (hv : v = v₁) (hw : w = w₁) :
    P.glue D hD₀ t s X z Y v w =
      (P.joined t s).value k r D (P.piece (t.comp s)) _ _
        (Class.ofDiffeo (seamDiffeo (valueBordism (fun _ : PUnit.{1} => circle) m s)
          (valueBordism (fun _ : PUnit.{1} => circle) m t)))
        (G.glue (κ.obj ∘ letterColour c Y) (κ.dual ∘ letterColour b z) (κ.obj ∘ letterColour b z)
          (κ.dual ∘ letterColour a X) (fun j => κ.pairing (letterColour b z j)) v₁ w₁) := by
  subst hG hv hw
  rfl

omit [Unique A₀.Letter] in
set_option maxHeartbeats 800000 in
-- the spaces of the tensor products are compared with those of the unions
/-- The regrouping past the seams carries the glued unions of chosen pieces to the union of the
glued pieces. -/
theorem value_tensorator_glue (f : BinarySentence G₁ b c) (g : BinarySentence G₁ b' c')
    (f' : BinarySentence G₁ a b) (g' : BinarySentence G₁ a' b') (X : WordColour κ.Colour a)
    (z : WordColour κ.Colour b) (Y : WordColour κ.Colour c) (X' : WordColour κ.Colour a')
    (z' : WordColour κ.Colour b') (Y' : WordColour κ.Colour c')
    (v : colourSpace r κ (P.piece f') X z) (v' : colourSpace r κ (P.piece g') X' z')
    (w : colourSpace r κ (P.piece f) z Y) (w' : colourSpace r κ (P.piece g) z' Y') :
    (P.piece ((f.tensor g).comp (f'.tensor g'))).value k r D
        (P.piece ((f.comp f').tensor (g.comp g')))
        (κ.obj ∘ letterColour (c.tensor c') (Y, Y')) (κ.dual ∘ letterColour (a.tensor a') (X, X'))
        (Class.ofDiffeo (sumGlueDiffeo (valueBordism (fun _ : PUnit.{1} => circle) m f')
          (valueBordism (fun _ : PUnit.{1} => circle) m g') (valueBordism
            (fun _ : PUnit.{1} => circle) m f)
          (valueBordism (fun _ : PUnit.{1} => circle) m g)))
        (P.glue D hD₀ (f.tensor g) (f'.tensor g') (X, X') (z, z') (Y, Y')
          (P.unionEquiv D hD₀ f' g' X z X' z' (v ⊗ₜ v'))
          (P.unionEquiv D hD₀ f g z Y z' Y' (w ⊗ₜ w'))) =
      P.unionEquiv D hD₀ (f.comp f') (g.comp g') X Y X' Y'
        (P.glue D hD₀ f f' X z Y v w ⊗ₜ P.glue D hD₀ g g' X' z' Y' v' w') := by
  refine (P.exists_glued_eq f f').elim fun gA h => h.elim fun gR h => h.elim fun hJ eJ => ?_
  refine (P.exists_glued_eq g g').elim fun gA' h => h.elim fun gR' h => h.elim fun hJ' eJ' => ?_
  refine (P.exists_glued_eq (f.tensor g) (f'.tensor g')).elim fun GA h => h.elim fun GR h =>
    h.elim fun hR eR => ?_
  have he := ofDiffeo_interchange_seam (valueBordism (fun _ : PUnit.{1} => circle) m f')
    (valueBordism (fun _ : PUnit.{1} => circle) m g') (valueBordism
      (fun _ : PUnit.{1} => circle) m f)
    (valueBordism (fun _ : PUnit.{1} => circle) m g)
    (exists_rightUnitorDiffeo (a := a) (b := b)
      (valueBordism (fun _ : PUnit.{1} => circle) m f')).choose_spec
    (exists_rightUnitorDiffeo (a := a') (b := b')
      (valueBordism (fun _ : PUnit.{1} => circle) m g')).choose_spec
    (exists_rightUnitorDiffeo (a := a.tensor a') (b := b.tensor b')
      (valueBordism (fun _ : PUnit.{1} => circle) m (f'.tensor g'))).choose_spec
  have key := Piece.value_tensor_glue (T := P.piece ((f.tensor g).comp (f'.tensor g')))
    (XT := P.piece ((f.comp f').tensor (g.comp g'))) D hD₀ hJ hJ' hR (P.isUnion f' g')
    (P.isUnion f g) (P.isUnion (f.comp f') (g.comp g'))
    (seamDiffeo (valueBordism (fun _ : PUnit.{1} => circle) m f') (valueBordism
      (fun _ : PUnit.{1} => circle) m f))
    (seamDiffeo (valueBordism (fun _ : PUnit.{1} => circle) m g') (valueBordism
      (fun _ : PUnit.{1} => circle) m g))
    (seamDiffeo (valueBordism (fun _ : PUnit.{1} => circle) m (f'.tensor g'))
      (valueBordism (fun _ : PUnit.{1} => circle) m (f.tensor g)))
    (sumGlueDiffeo (valueBordism (fun _ : PUnit.{1} => circle) m f') (valueBordism
      (fun _ : PUnit.{1} => circle) m g')
      (valueBordism (fun _ : PUnit.{1} => circle) m f) (valueBordism
        (fun _ : PUnit.{1} => circle) m g)) he
    (comp_letterColour_tensor κ.obj Y Y') (comp_letterColour_tensor κ.dual z z')
    (comp_letterColour_tensor κ.obj z z') (comp_letterColour_tensor κ.dual X X')
    (π := fun j => κ.pairing (letterColour (A₀ := A₀) b z j))
    (π' := fun j => κ.pairing (letterColour (A₀ := A₀) b' z' j))
    (π₂ := fun j => κ.pairing (letterColour (A₀ := A₀) (b.tensor b') (z, z') j))
    (fun j => by cases j <;> rfl) v w v' w'
  have hl := P.glue_apply D hD₀ (f.tensor g) (f'.tensor g') (X, X') (z, z') (Y, Y') _ _ eR
    (P.unionEquiv_apply D hD₀ f' g' X z X' z' v v' rfl rfl)
    (P.unionEquiv_apply D hD₀ f g z Y z' Y' w w' rfl rfl)
  have hr := P.unionEquiv_apply D hD₀ (f.comp f') (g.comp g') X Y X' Y' _ _
    (P.glue_apply D hD₀ f f' X z Y v w eJ rfl rfl)
    (P.glue_apply D hD₀ g g' X' z' Y' v' w' eJ' rfl rfl)
  refine Eq.trans ?_ (key.trans (Eq.trans ?_ hr.symm))
  · refine apply_congr rfl (hl.trans ?_)
    refine apply_congr ?_ (apply_congr (apply_congr ?_ ?_) ?_)
    · rfl
    · rfl
    · refine apply_congr ?_ (apply_congr ?_ (apply_congr ?_ (tmul_congr ?_ ?_))) <;> rfl
    · refine apply_congr ?_ (apply_congr ?_ (apply_congr ?_ (tmul_congr ?_ ?_))) <;> rfl
  · refine apply_congr ?_ (apply_congr ?_ (apply_congr ?_ (tmul_congr ?_ ?_)))
    · rfl
    · rfl
    · rfl
    · refine apply_congr ?_ (apply_congr (apply_congr ?_ ?_) ?_) <;> rfl
    · refine apply_congr ?_ (apply_congr (apply_congr ?_ ?_) ?_) <;> rfl

/-- **The tensorator carries glued unions to unions of glued states.** -/
theorem tensorator_system (f : BinarySentence G₁ b c) (g : BinarySentence G₁ b' c')
    (f' : BinarySentence G₁ a b) (g' : BinarySentence G₁ a' b') (X : WordColour κ.Colour a)
    (z : WordColour κ.Colour b) (Y : WordColour κ.Colour c) (X' : WordColour κ.Colour a')
    (z' : WordColour κ.Colour b') (Y' : WordColour κ.Colour c')
    (v : (P.system D hD₀ t₂).space f' X z) (v' : (P.system D hD₀ t₂).space g' X' z')
    (w : (P.system D hD₀ t₂).space f z Y) (w' : (P.system D hD₀ t₂).space g z' Y') :
    (P.system D hD₀ t₂).act (.ofSym (.tensorator f g f' g')) (X, X') (Y, Y')
        ((P.system D hD₀ t₂).glue (f.tensor g) (f'.tensor g') (X, X') (z, z') (Y, Y')
          ((P.system D hD₀ t₂).union f' g' X z X' z' v v')
          ((P.system D hD₀ t₂).union f g z Y z' Y' w w')) =
      (P.system D hD₀ t₂).union (f.comp f') (g.comp g') X Y X' Y'
        ((P.system D hD₀ t₂).glue f f' X z Y v w)
        ((P.system D hD₀ t₂).glue g g' X' z' Y' v' w') :=
  P.value_tensorator_glue D hD₀ f g f' g' X z Y X' z' Y' v v' w w'

end PieceChoice

end ShortProofs.TuraevViroExtended.Pieces

end
