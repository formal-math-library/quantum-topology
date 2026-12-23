/-
The spaces of arrows of a change of objects.
-/
import Canon.Bridge.Proofs.HigherCat.PointedMorita.Induction.HomSquare
import Canon.Lemmas.HigherCat.LoopingBasedPart
import Canon.PrTensor.FramedFieldTheory.Proofs.Part.FibreComparison
import Canon.PrTensor.FramedFieldTheory.Proofs.Part.PointedObjects

/-!
# Spaces of arrows of a change of objects

The level `(1, K)` of a change of objects is the strict pullback of that of the space along the
fibration from the squares of its levels `(0, K)`. Hence its projection is an equivalence on
spaces of arrows: a change of objects changes only the objects.

## Main results

* `BraidedDualizability.FramedPart.isWeakEquivalence_homSpaceMap_repointedι`.
-/

universe u v w

open CategoryTheory Simplicial Opposite HigherCat HigherCat.NUpleSimplicialSpace Limits
  MonoidalCategory CartesianMonoidalCategory HomotopicalAlgebra SSet.modelCategoryQuillen

namespace BraidedDualizability.FramedPart

section Squares

/-- A strict pullback along a fibration of Kan complexes has the same homotopy fibres. -/
theorem isWeakEquivalence_fibre_of_isPullback {A B W P : SSet.{u}} {D : W ⟶ P} {a : W ⟶ A}
    {ψ : P ⟶ B} {d : A ⟶ B} [Fibration ψ] [SSet.KanComplex A] [SSet.KanComplex B]
    [SSet.KanComplex W] [SSet.KanComplex P] (sq : IsPullback D a ψ d) (y : Δ[0] ⟶ P)
    (z : Δ[0] ⟶ B) (hf : D ≫ ψ = a ≫ d) (hg : y ≫ ψ = 𝟙 _ ≫ z) :
    IsWeakEquivalence
      (hoPullback.map (f := D) (g := y) (f' := d) (g' := z) a (𝟙 _) ψ hf hg) := by
  exact isWeakEquivalence_fibre_of_isWeakEquivalence_lift
    (isWeakEquivalence_hoPullback_lift_of_isPullback sq) y z hf hg

variable {A Z C C₀ Y Y₀ : SSet.{u}} {v : A ⟶ C} {v₀ : Z ⟶ C₀} {π₀ π₁ : C ⟶ C₀} {p : Y ⟶ C}
  {p₀ : Y₀ ⟶ C₀} {r₀ r₁ : Y ⟶ Y₀} {d₀ d₁ : A ⟶ Z}

/-- When `C` and `Y` are squares of `C₀` and `Y₀`, the homotopy fibre product over `C` is the
strict pullback along the squares of the homotopy fibre product over `C₀`. -/
theorem isPullback_hoPullback_fst_tensor [IsIso (lift π₀ π₁)] [IsIso (lift r₀ r₁)]
    (hv₀ : v ≫ π₀ = d₀ ≫ v₀) (hv₁ : v ≫ π₁ = d₁ ≫ v₀)
    (hp₀ : p ≫ π₀ = r₀ ≫ p₀) (hp₁ : p ≫ π₁ = r₁ ≫ p₀) :
    IsPullback (lift (hoPullback.map d₀ r₀ π₀ hv₀ hp₀) (hoPullback.map d₁ r₁ π₁ hv₁ hp₁))
      (hoPullback.fst v p) (hoPullback.fst v₀ p₀ ⊗ₘ hoPullback.fst v₀ p₀) (lift d₀ d₁) := by
  have hw : lift (hoPullback.map d₀ r₀ π₀ hv₀ hp₀) (hoPullback.map d₁ r₁ π₁ hv₁ hp₁) ≫
      (hoPullback.fst v₀ p₀ ⊗ₘ hoPullback.fst v₀ p₀) = hoPullback.fst v p ≫ lift d₀ d₁ := by
    ext : 1 <;> simp
  refine ⟨⟨hw⟩, ⟨?_⟩⟩
  let S := PullbackCone (hoPullback.fst v₀ p₀ ⊗ₘ hoPullback.fst v₀ p₀) (lift d₀ d₁)
  let t : ∀ s : S, s.pt ⟶ Y := fun s =>
    lift (s.fst ≫ fst _ _ ≫ hoPullback.snd v₀ p₀) (s.fst ≫ snd _ _ ≫ hoPullback.snd v₀ p₀) ≫
      inv (lift r₀ r₁)
  let r : ∀ s : S, s.pt ⟶ pathSpace C := fun s => MonoidalClosed.curry
    (lift (MonoidalClosed.uncurry (s.fst ≫ fst _ _ ≫ hoPullback.path v₀ p₀))
      (MonoidalClosed.uncurry (s.fst ≫ snd _ _ ≫ hoPullback.path v₀ p₀)) ≫ inv (lift π₀ π₁))
  have ht₀ : ∀ s, t s ≫ r₀ = s.fst ≫ fst _ _ ≫ hoPullback.snd v₀ p₀ := fun s => by
    rw [Category.assoc, show inv (lift r₀ r₁) ≫ r₀ = fst _ _ by rw [IsIso.inv_comp_eq, lift_fst],
      lift_fst]
  have ht₁ : ∀ s, t s ≫ r₁ = s.fst ≫ snd _ _ ≫ hoPullback.snd v₀ p₀ := fun s => by
    rw [Category.assoc, show inv (lift r₀ r₁) ≫ r₁ = snd _ _ by rw [IsIso.inv_comp_eq, lift_snd],
      lift_snd]
  have hr₀ : ∀ s, r s ≫ (ihom Δ[1]).map π₀ = s.fst ≫ fst _ _ ≫ hoPullback.path v₀ p₀ := fun s => by
    apply MonoidalClosed.uncurry_injective
    rw [MonoidalClosed.uncurry_natural_right, MonoidalClosed.uncurry_curry, Category.assoc,
      show inv (lift π₀ π₁) ≫ π₀ = fst _ _ by rw [IsIso.inv_comp_eq, lift_fst], lift_fst]
  have hr₁ : ∀ s, r s ≫ (ihom Δ[1]).map π₁ = s.fst ≫ snd _ _ ≫ hoPullback.path v₀ p₀ := fun s => by
    apply MonoidalClosed.uncurry_injective
    rw [MonoidalClosed.uncurry_natural_right, MonoidalClosed.uncurry_curry, Category.assoc,
      show inv (lift π₀ π₁) ≫ π₁ = snd _ _ by rw [IsIso.inv_comp_eq, lift_snd], lift_snd]
  clear_value t r
  have hd₀ : ∀ s : S, s.fst ≫ fst _ _ ≫ hoPullback.fst v₀ p₀ = s.snd ≫ d₀ := fun s => by
    simpa using congrArg (· ≫ fst _ _) s.condition
  have hd₁ : ∀ s : S, s.fst ≫ snd _ _ ≫ hoPullback.fst v₀ p₀ = s.snd ≫ d₁ := fun s => by
    simpa using congrArg (· ≫ snd _ _) s.condition
  have pairC : ∀ {T : SSet.{u}} (a b : T ⟶ C), a ≫ π₀ = b ≫ π₀ → a ≫ π₁ = b ≫ π₁ → a = b :=
    fun a b h₀ h₁ => (cancel_mono (lift π₀ π₁)).1 (by ext : 1 <;> simp [h₀, h₁])
  have pairY : ∀ {T : SSet.{u}} (a b : T ⟶ Y), a ≫ r₀ = b ≫ r₀ → a ≫ r₁ = b ≫ r₁ → a = b :=
    fun a b h₀ h₁ => (cancel_mono (lift r₀ r₁)).1 (by ext : 1 <;> simp [h₀, h₁])
  have e₀ : ∀ s, s.snd ≫ v = r s ≫ pathSpace.ev C 0 := fun s => by
    refine pairC _ _ ?_ ?_
    · rw [Category.assoc, hv₀, Category.assoc, ← pathSpace.map_ev, reassoc_of% hr₀ s,
        ← hoPullback.condition₀, ← reassoc_of% hd₀ s]
    · rw [Category.assoc, hv₁, Category.assoc, ← pathSpace.map_ev, reassoc_of% hr₁ s,
        ← hoPullback.condition₀, ← reassoc_of% hd₁ s]
  have e₁ : ∀ s, t s ≫ p = r s ≫ pathSpace.ev C 1 := fun s => by
    refine pairC _ _ ?_ ?_
    · rw [Category.assoc, hp₀, Category.assoc, ← pathSpace.map_ev, reassoc_of% hr₀ s,
        ← hoPullback.condition₁, reassoc_of% ht₀ s]
    · rw [Category.assoc, hp₁, Category.assoc, ← pathSpace.map_ev, reassoc_of% hr₁ s,
        ← hoPullback.condition₁, reassoc_of% ht₁ s]
  refine PullbackCone.IsLimit.mk _ (fun s => hoPullback.mk s.snd (t s) (r s) (e₀ s) (e₁ s))
    (fun s => ?_) (fun s => hoPullback.mk_fst _ _ _ _ _) (fun s m h₁ h₂ => ?_)
  · ext : 1
    · rw [Category.assoc, lift_fst]
      refine hoPullback.hom_ext ?_ ?_ ?_ <;> simp [hd₀, ht₀, hr₀]
    · rw [Category.assoc, lift_snd]
      refine hoPullback.hom_ext ?_ ?_ ?_ <;> simp [hd₁, ht₁, hr₁]
  · refine hoPullback.hom_ext (by simpa using h₂) ?_ ?_
    · rw [hoPullback.mk_snd]
      refine pairY _ _ ?_ ?_
      · rw [ht₀, ← h₁]
        simp
      · rw [ht₁, ← h₁]
        simp
    · rw [hoPullback.mk_path]
      apply MonoidalClosed.uncurry_injective
      refine pairC _ _ ?_ ?_
      · rw [← MonoidalClosed.uncurry_natural_right, ← MonoidalClosed.uncurry_natural_right, hr₀,
          ← h₁]
        simp
      · rw [← MonoidalClosed.uncurry_natural_right, ← MonoidalClosed.uncurry_natural_right, hr₁,
          ← h₁]
        simp

end Squares

variable {n : ℕ} {J : Type w} [Category.{v} J] {A : J ⥤ NUpleSimplicialSpace.{u} (n + 1)}
  {Q : J ⥤ SSet.{u}} {g : Q ⟶ A ⋙ objectSpace n}

/-- Over a level `(a, k)` the projection is the projection of the homotopy fibre product. -/
theorem repointedι_app_cons (j : J) (a : SimplexCategory) (k : Fin n → SimplexCategory) :
    ((repointedι A g).app j).app (op ((consFunctor n).obj (a, k))) =
      hoPullback.fst (vertexLegAt A j (op a) (op k))
        ((vertexPower.obj (op a)).map (markAt A g j (op k))) := by
  rw [repointedι_app_app]
  have h : relabelFirst n ((consFunctor n).obj (a, k)) = 𝟙 _ :=
    funext fun i => Fin.cases rfl (fun _ => rfl) i
  have h' : (A.obj j).map (relabelFirst n ((consFunctor n).obj (a, k))).op = 𝟙 _ :=
    (congrArg (fun t => (A.obj j).map t.op) h).trans ((A.obj j).map_id _)
  exact (congrArg (hoPullback.fst _ _ ≫ ·) h').trans (Category.comp_id _)

/-- The images of the new objects commute with the faces to `⦋0⦌`. -/
theorem markAt_proj (j : J) (k : (Fin n → SimplexCategory)ᵒᵖ) (v : Fin 2) :
    (vertexPower.obj (op ⦋1⦌)).map (markAt A g j k) ≫ vertexPower.proj _ v =
      vertexPower.proj _ v ≫ (vertexPower.obj (op ⦋0⦌)).map (markAt A g j k) :=
  vertexPower.hom_ext fun _ => rfl

/-- The uncurried structure maps in the first direction. -/
theorem uncurry_map_id_first (F : J ⥤ SimplicialObject (NUpleSimplicialSpace.{u} n)) (j : J)
    {a a' : SimplexCategoryᵒᵖ} (φ : a ⟶ a') (k : (Fin n → SimplexCategory)ᵒᵖ) :
    (Functor.uncurry.obj (Functor.uncurry.obj F)).map
        (Prod.mkHom (Prod.mkHom (𝟙 j) φ) (𝟙 k)) = ((F.obj j).map φ).app k := by
  show ((F.map (𝟙 j)).app a ≫ (F.obj j).map φ).app k ≫ ((F.obj j).obj a').map (𝟙 k) =
    ((F.obj j).map φ).app k
  simp

/-- The faces to `⦋0⦌` of a change of objects are the maps of homotopy fibre products. -/
theorem repointed_map_face (j : J) (k : (Fin n → SimplexCategory)ᵒᵖ) (v : Fin 2) :
    (((repointed A g).obj j).curry.map (SimplexCategory.const ⦋0⦌ ⦋1⦌ v).op).app k =
      hoPullback.map (((A.obj j).curry.map (SimplexCategory.const ⦋0⦌ ⦋1⦌ v).op).app k)
        (vertexPower.proj (Q.obj j) v) (vertexPower.proj _ v)
        (coskVertices_app_one_proj (A.obj j) k v) (markAt_proj j k v) := by
  let φ := (SimplexCategory.const ⦋0⦌ ⦋1⦌ v).op
  have e : (((repointed A g).obj j).curry.map φ).app k =
      (((repointedLevels A g).obj j).map φ).app k := by
    show (((repointedLevels A g).obj j).map φ).app k ≫
      (((repointedLevels A g).obj j).obj (op ⦋0⦌)).map (𝟙 k) = _
    simp
  refine e.trans ?_
  show hoPullback.map _ _ _
    ((vertexLegs A).naturality (Prod.mkHom (Prod.mkHom (𝟙 j) φ) (𝟙 k))).symm
    ((markLegs A g).naturality (Prod.mkHom (Prod.mkHom (𝟙 j) φ) (𝟙 k))).symm = _
  refine hoPullback.map_congr _ _ ?_ ?_ ?_
  · exact (uncurry_map_id_first (A ⋙ splitFirst n) j φ k).trans rfl
  · refine (uncurry_map_id_first ((Q ⋙ Functor.const _) ⋙ vertexPowers n) j φ k).trans ?_
    exact vertexPower.hom_ext fun _ => rfl
  · refine (uncurry_map_id_first (zeroRow A ⋙ vertexPowers n) j φ k).trans ?_
    exact vertexPower.hom_ext fun _ => rfl

/-- Over each index of the later directions the level `1` of a change of objects is the strict
pullback of that of the space along the squares of the projections in level `0`. -/
theorem isPullback_repointedι_levelOne (j : J) (k : (Fin n → SimplexCategory)ᵒᵖ) :
    IsPullback
      (lift ((((repointed A g).obj j).curry.map (SimplexCategory.const ⦋0⦌ ⦋1⦌ 0).op).app k)
        ((((repointed A g).obj j).curry.map (SimplexCategory.const ⦋0⦌ ⦋1⦌ 1).op).app k))
      (((curryMap ((repointedι A g).app j)).app (op ⦋1⦌)).app k)
      (((curryMap ((repointedι A g).app j)).app (op ⦋0⦌)).app k ⊗ₘ
        ((curryMap ((repointedι A g).app j)).app (op ⦋0⦌)).app k)
      (lift (((A.obj j).curry.map (SimplexCategory.const ⦋0⦌ ⦋1⦌ 0).op).app k)
        (((A.obj j).curry.map (SimplexCategory.const ⦋0⦌ ⦋1⦌ 1).op).app k)) := by
  have hq : ∀ a : SimplexCategory, ((curryMap ((repointedι A g).app j)).app (op a)).app k =
      hoPullback.fst (vertexLegAt A j (op a) k)
        ((vertexPower.obj (op a)).map (markAt A g j k)) :=
    fun a => repointedι_app_cons j a k.unop
  simp only [repointed_map_face, hq]
  exact @isPullback_hoPullback_fst_tensor _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _
    (isIso_lift_vertexPower_proj _) (isIso_lift_vertexPower_proj _)
    (coskVertices_app_one_proj (A.obj j) k 0) (coskVertices_app_one_proj (A.obj j) k 1)
    (markAt_proj j k 0) (markAt_proj j k 1)

/-- The squares of the projections in level `0` are Kan fibrations. -/
theorem fibration_repointedι_zero_tensor {j : J} [SSet.KanComplex (Q.obj j)]
    (hA : ∀ K, SSet.KanComplex ((A.obj j).obj K)) (k : (Fin n → SimplexCategory)ᵒᵖ) :
    Fibration (((curryMap ((repointedι A g).app j)).app (op ⦋0⦌)).app k ⊗ₘ
      ((curryMap ((repointedι A g).app j)).app (op ⦋0⦌)).app k) := by
  have kP : SSet.KanComplex ((vertexPower.obj (op ⦋0⦌)).obj
      ((((splitFirst n).obj (A.obj j)).obj (op ⦋0⦌)).obj k)) :=
    @kanComplex_vertexPower _ _ (hA (op ((consFunctor n).obj (⦋0⦌, k.unop))))
  have kQ := kanComplex_vertexPower (op ⦋0⦌) (Q.obj j)
  have hq : ((curryMap ((repointedι A g).app j)).app (op ⦋0⦌)).app k =
      hoPullback.fst (vertexLegAt A j (op ⦋0⦌) k)
        ((vertexPower.obj (op ⦋0⦌)).map (markAt A g j k)) :=
    repointedι_app_cons j ⦋0⦌ k.unop
  rw [hq]
  exact @fibration_tensorHom _ _ _ _ _ _
    (@fibration_hoPullback_fst _ _ _ (vertexLegAt A j (op ⦋0⦌) k)
      ((vertexPower.obj (op ⦋0⦌)).map (markAt A g j k)) kQ kP)
    (@fibration_hoPullback_fst _ _ _ (vertexLegAt A j (op ⦋0⦌) k)
      ((vertexPower.obj (op ⦋0⦌)).map (markAt A g j k)) kQ kP)

/-- A change of objects is an equivalence on spaces of arrows. -/
theorem isWeakEquivalence_homSpaceMap_repointedι {j : J} [SSet.KanComplex (Q.obj j)]
    (hA : ∀ K, SSet.KanComplex ((A.obj j).obj K)) (b b' : ((repointed A g).obj j).Obj)
    (k : (Fin n → SimplexCategory)ᵒᵖ) :
    IsWeakEquivalence ((homSpaceMap ((repointedι A g).app j) b b').app k) := by
  have kS : ∀ a, SSet.KanComplex ((((splitFirst n).obj (A.obj j)).obj a).obj k) :=
    fun a => hA (op ((consFunctor n).obj (a.unop, k.unop)))
  have : SSet.KanComplex (((A.obj j).curry _⦋1⦌).obj k) := kS _
  have : SSet.KanComplex (((A.obj j).curry _⦋0⦌).obj k) := kS _
  have := kanComplex_tensor (((A.obj j).curry _⦋0⦌).obj k) (((A.obj j).curry _⦋0⦌).obj k)
  have : SSet.KanComplex ((((repointed A g).obj j).curry _⦋1⦌).obj k) :=
    kanComplex_repointed hA _
  have : SSet.KanComplex ((((repointed A g).obj j).curry _⦋0⦌).obj k) :=
    kanComplex_repointed hA _
  have := kanComplex_tensor ((((repointed A g).obj j).curry _⦋0⦌).obj k)
    ((((repointed A g).obj j).curry _⦋0⦌).obj k)
  have hψ := fibration_repointedι_zero_tensor (g := g) hA k
  have sq := isPullback_repointedι_levelOne (A := A) (g := g) j k
  let ι := curryMap ((repointedι A g).app j)
  have hf : lift (((repointed A g).obj j).curry.map (SimplexCategory.const ⦋0⦌ ⦋1⦌ 0).op)
        (((repointed A g).obj j).curry.map (SimplexCategory.const ⦋0⦌ ⦋1⦌ 1).op) ≫
          (ι.app (op ⦋0⦌) ⊗ₘ ι.app (op ⦋0⦌)) =
      ι.app (op ⦋1⦌) ≫ lift ((A.obj j).curry.map (SimplexCategory.const ⦋0⦌ ⦋1⦌ 0).op)
        ((A.obj j).curry.map (SimplexCategory.const ⦋0⦌ ⦋1⦌ 1).op) := by
    ext : 1 <;> simp [ι]
  have hg : lift (((repointed A g).obj j).objPoint b) (((repointed A g).obj j).objPoint b') ≫
        (ι.app (op ⦋0⦌) ⊗ₘ ι.app (op ⦋0⦌)) =
      𝟙 _ ≫ lift ((A.obj j).objPoint (objMap ((repointedι A g).app j) b))
        ((A.obj j).objPoint (objMap ((repointedι A g).app j) b')) := by
    ext : 1 <;> simp [ι, objPoint_comp_curryMap]
  exact @isWeakEquivalence_fibre_of_isPullback _ _ _ _ _ _ _ _ hψ (kS _) ‹_› ‹_› ‹_› sq _ _
    (congrArg (fun t => t.app k) hf) (congrArg (fun t => t.app k) hg)

end BraidedDualizability.FramedPart
