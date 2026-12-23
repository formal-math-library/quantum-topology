import Canon.Other.Proofs.Lemmas.TQFT.Extended.StructureNaturality
import Canon.Other.Proofs.Lemmas.TQFT.Extended.TensoratorNaturality
import Canon.Other.Proofs.TQFT.Extended.GraphCell

/-!
# Comparisons of composition with disjoint union along structure relabellings

The comparisons of composition with disjoint union correspond along rebracketings and exchanges of
the summands, and along the relabellings which drop an empty summand.
-/

open Set CategoryTheory Bicategory

noncomputable section

namespace Canon

open MooreBordism SignedSubmanifold

universe u

variable {ε : Type u} [InvolutiveNeg ε]

namespace MooreBordism.Relabelling

variable {X Y Z X' Y' Z' : BordismPoints ε} {M : MooreBordism X Y} {N : MooreBordism X' Y'}
  {P : MooreBordism Y Z} {Q : MooreBordism Y' Z'} {a : BordismAmbient → BordismAmbient}

/-- A relabelling given by a map of positions is that map at the target. -/
theorem eqOn_target_of_position (φ : M.Relabelling N)
    (h : EqOn φ.toFun (Prod.map _root_.id a) M.toSubmanifold.carrier) :
    EqOn φ.target.toFun a Y.toSubmanifold.carrier := fun u hu => by
  have hm : ((M.length, u) : ℝ × BordismAmbient) ∈ M.toSubmanifold.carrier :=
    (M.mem_iff_of_length_le le_rfl).1.2 ⟨trivial, hu⟩
  simpa using congrArg Prod.snd ((φ.toFun_of_length_le hm le_rfl).symm.trans (h hm))

/-- A relabelling given by a map of positions is that map at the source. -/
theorem eqOn_source_of_position (φ : M.Relabelling N)
    (h : EqOn φ.toFun (Prod.map _root_.id a) M.toSubmanifold.carrier) :
    EqOn φ.source.toFun a X.toSubmanifold.carrier := fun u hu => by
  have hm : ((0, u) : ℝ × BordismAmbient) ∈ M.toSubmanifold.carrier :=
    (M.mem_iff_of_neg le_rfl).1.2 ⟨trivial, hu⟩
  simpa using congrArg Prod.snd ((φ.toFun_of_nonpos hm le_rfl).symm.trans (h hm))

/-- Relabellings given by one map of positions match. -/
theorem eqOn_junction_of_position (φ : M.Relabelling N) (ψ : P.Relabelling Q)
    (h : EqOn φ.toFun (Prod.map _root_.id a) M.toSubmanifold.carrier)
    (h' : EqOn ψ.toFun (Prod.map _root_.id a) P.toSubmanifold.carrier) :
    EqOn φ.target.toFun ψ.source.toFun Y.toSubmanifold.carrier := fun _ hu =>
  (φ.eqOn_target_of_position h hu).trans (ψ.eqOn_source_of_position h' hu).symm

/-- A concatenation of relabellings given by one map of positions is given by it. -/
theorem eqOn_hcomp_position (φ : M.Relabelling N) (ψ : P.Relabelling Q)
    (h : EqOn φ.toFun (Prod.map _root_.id a) M.toSubmanifold.carrier)
    (h' : EqOn ψ.toFun (Prod.map _root_.id a) P.toSubmanifold.carrier)
    (j : EqOn φ.target.toFun ψ.source.toFun Y.toSubmanifold.carrier) :
    EqOn (φ.hcomp ψ j).toFun (Prod.map _root_.id a) (M.comp P).toSubmanifold.carrier := by
  intro p hp
  simp only [hcomp_toFun, hcompFun]
  split_ifs with hc
  · exact h ((mem_comp_cases hp).1 hc)
  · rw [h' ((mem_comp_cases hp).2 (not_le.1 hc))]
    simp [Prod.ext_iff]

end MooreBordism.Relabelling

namespace BordismPoints

variable {X Y Z X' Y' Z' X'' Y'' Z'' : BordismPoints ε} {f : X ⟶ Y} {g : Y ⟶ Z} {f' : X' ⟶ Y'}
  {g' : Y' ⟶ Z'} {f'' : X'' ⟶ Y''} {g'' : Y'' ⟶ Z''}

/-- Lengthening and undoing it is the identity. -/
theorem shapeIso_comp_inv {A B : BordismPoints ε} (x y : A ⟶ B)
    (h : x.toSubmanifold = y.toSubmanifold) :
    TwoCell.ofShapeEq h ≫ TwoCell.ofShapeEq h.symm = 𝟙 x :=
  (TwoCell.shapeIso h).hom_inv_id

/-- The comparisons for three summands correspond along rebracketings. -/
theorem corresponds_sumComp₃
    (φ : Relabelling (sumHom (sumHom f f') f'') (sumHom f (sumHom f' f'')))
    (ψ : Relabelling (sumHom (sumHom g g') g'') (sumHom g (sumHom g' g'')))
    (χ : Relabelling (sumHom (sumHom (f ≫ g) (f' ≫ g')) (f'' ≫ g''))
      (sumHom (f ≫ g) (sumHom (f' ≫ g') (f'' ≫ g''))))
    (hφ : EqOn φ.toFun (Prod.map _root_.id pointTags.assocMap)
      (sumHom (sumHom f f') f'').toSubmanifold.carrier)
    (hψ : EqOn ψ.toFun (Prod.map _root_.id pointTags.assocMap)
      (sumHom (sumHom g g') g'').toSubmanifold.carrier)
    (hχ : EqOn χ.toFun (Prod.map _root_.id pointTags.assocMap)
      (sumHom (sumHom (f ≫ g) (f' ≫ g')) (f'' ≫ g'')).toSubmanifold.carrier) :
    TwoCell.Corresponds (φ.hcomp ψ (Relabelling.eqOn_junction_of_position φ ψ hφ hψ)) χ
      (sumComp₃Left f f' f'' g g' g'') (sumComp₃Right f f' f'' g g' g'') := by
  set L := max (max (length f) (length f')) (length f'')
  set K := max (max (length g) (length g')) (length g'')
  have hf : length f ≤ L ∧ length f' ≤ L ∧ length f'' ≤ L :=
    ⟨(le_max_left _ _).trans (le_max_left _ _), (le_max_right _ _).trans (le_max_left _ _),
      le_max_right _ _⟩
  have hg : length g ≤ K ∧ length g' ≤ K ∧ length g'' ≤ K :=
    ⟨(le_max_left _ _).trans (le_max_left _ _), (le_max_right _ _).trans (le_max_left _ _),
      le_max_right _ _⟩
  let F : X ⟶ Y := MooreBordism.withLength f L hf.1
  let F' : X' ⟶ Y' := MooreBordism.withLength f' L hf.2.1
  let F'' : X'' ⟶ Y'' := MooreBordism.withLength f'' L hf.2.2
  let G : Y ⟶ Z := MooreBordism.withLength g K hg.1
  let G' : Y' ⟶ Z' := MooreBordism.withLength g' K hg.2.1
  let G'' : Y'' ⟶ Z'' := MooreBordism.withLength g'' K hg.2.2
  let φp : Relabelling (sumHom (sumHom F F') F'') (sumHom F (sumHom F' F'')) :=
    φ.reshape rfl rfl (by show max (max L L) L = max L (max L L); simp)
      (max_le ((max_le (hf.1.trans (le_max_left L L)) (hf.2.1.trans (le_max_right L L))).trans
        (le_max_left _ _)) (hf.2.2.trans (le_max_right _ _)))
  let ψp : Relabelling (sumHom (sumHom G G') G'') (sumHom G (sumHom G' G'')) :=
    ψ.reshape rfl rfl (by show max (max K K) K = max K (max K K); simp)
      (max_le ((max_le (hg.1.trans (le_max_left K K)) (hg.2.1.trans (le_max_right K K))).trans
        (le_max_left _ _)) (hg.2.2.trans (le_max_right _ _)))
  obtain ⟨eL, heL⟩ := sumComp₃Left_hom_of_length_eq (f := F) (f' := F') (f'' := F'') (g := G)
    (g' := G') (g'' := G'') rfl rfl rfl rfl
  obtain ⟨eR, heR⟩ := sumComp₃Right_hom_of_length_eq (f := F) (f' := F') (f'' := F'') (g := G)
    (g' := G') (g'' := G'') rfl rfl rfl rfl
  let j := Relabelling.eqOn_junction_of_position φp ψp hφ hψ
  let χp := (Relabelling.ofEq eL.symm).trans ((φp.hcomp ψp j).trans (Relabelling.ofEq eR))
  have hχp : EqOn χp.toFun (Prod.map _root_.id pointTags.assocMap)
      (sumHom (sumHom (F ≫ G) (F' ≫ G')) (F'' ≫ G'')).toSubmanifold.carrier := fun p hp =>
    Relabelling.eqOn_hcomp_position φp ψp hφ hψ j
      ((Relabelling.ofEq eL.symm).isSignedMap_toFun.1 hp)
  let a : f ⟶ F := TwoCell.ofShapeEq rfl
  let a' : f' ⟶ F' := TwoCell.ofShapeEq rfl
  let a'' : f'' ⟶ F'' := TwoCell.ofShapeEq rfl
  let b : g ⟶ G := TwoCell.ofShapeEq rfl
  let b' : g' ⟶ G' := TwoCell.ofShapeEq rfl
  let b'' : g'' ⟶ G'' := TwoCell.ofShapeEq rfl
  let x : F ≫ G ⟶ f ≫ g :=
    TwoCell.hcomp (TwoCell.ofShapeEq rfl : F ⟶ f) (TwoCell.ofShapeEq rfl : G ⟶ g)
  let x' : F' ≫ G' ⟶ f' ≫ g' :=
    TwoCell.hcomp (TwoCell.ofShapeEq rfl : F' ⟶ f') (TwoCell.ofShapeEq rfl : G' ⟶ g')
  let x'' : F'' ≫ G'' ⟶ f'' ≫ g'' :=
    TwoCell.hcomp (TwoCell.ofShapeEq rfl : F'' ⟶ f'') (TwoCell.ofShapeEq rfl : G'' ⟶ g'')
  have hx : ∀ {A B C : BordismPoints ε} {u U : A ⟶ B} {v V : B ⟶ C}
      (h : u.toSubmanifold = U.toSubmanifold) (k : v.toSubmanifold = V.toSubmanifold),
      (TwoCell.hcomp (TwoCell.ofShapeEq h) (TwoCell.ofShapeEq k) : u ≫ v ⟶ U ≫ V) ≫
        (TwoCell.hcomp (TwoCell.ofShapeEq h.symm) (TwoCell.ofShapeEq k.symm) : U ≫ V ⟶ u ≫ v) =
        𝟙 (u ≫ v) := by
    intro A B C u U v V h k
    refine (TwoCell.hcomp_comp _ _ _ _).symm.trans ?_
    rw [shapeIso_comp_inv u U h, shapeIso_comp_inv v V k]
    exact TwoCell.hcomp_id u v
  have ex : (TwoCell.hcomp a b : f ≫ g ⟶ F ≫ G) ≫ x = 𝟙 (f ≫ g) := 
    hx (u := f) (U := F) (v := g) (V := G) rfl rfl
  have ex' : (TwoCell.hcomp a' b' : f' ≫ g' ⟶ F' ≫ G') ≫ x' = 𝟙 (f' ≫ g') := 
    hx (u := f') (U := F') (v := g') (V := G') rfl rfl
  have ex'' : (TwoCell.hcomp a'' b'' : f'' ≫ g'' ⟶ F'' ≫ G'') ≫ x'' = 𝟙 (f'' ≫ g'') := 
    hx (u := f'') (U := F'') (v := g'') (V := G'') rfl rfl
  have split₁ : sumComp₃Left f f' f'' g g' g'' =
      (TwoCell.hcomp (sumHom₂ (sumHom₂ a a') a'') (sumHom₂ (sumHom₂ b b') b'') :
        (sumHom (sumHom f f') f'') ≫ (sumHom (sumHom g g') g'') ⟶
          (sumHom (sumHom F F') F'') ≫ (sumHom (sumHom G G') G'')) ≫
        eqToHom eL ≫ sumHom₂ (sumHom₂ x x') x'' := by
    rw [← heL, ← Category.assoc, sumComp₃Left_naturality a a' a'' b b' b'', Category.assoc,
      ← sumHom₂_comp,
      ← sumHom₂_comp, ex, ex', ex'', sumHom₂_id, sumHom₂_id, Category.comp_id]
  have split₂ : sumComp₃Right f f' f'' g g' g'' =
      (TwoCell.hcomp (sumHom₂ a (sumHom₂ a' a'')) (sumHom₂ b (sumHom₂ b' b'')) :
        (sumHom f (sumHom f' f'')) ≫ (sumHom g (sumHom g' g'')) ⟶
          (sumHom F (sumHom F' F'')) ≫ (sumHom G (sumHom G' G''))) ≫
        eqToHom eR ≫ sumHom₂ x (sumHom₂ x' x'') := by
    rw [← heR, ← Category.assoc, sumComp₃Right_naturality a a' a'' b b' b'', Category.assoc,
      ← sumHom₂_comp,
      ← sumHom₂_comp, ex, ex', ex'', sumHom₂_id, sumHom₂_id, Category.comp_id]
  have c₁ := (TwoCell.Corresponds.associator φ φp hφ hφ a a' a'').hcomp
    (TwoCell.Corresponds.associator ψ ψp hψ hψ b b' b'')
    (Relabelling.eqOn_junction_of_position φ ψ hφ hψ) j
    (Relabelling.eqOn_junction_of_position φp ψ hφ hψ)
  have c₂ : TwoCell.Corresponds (φp.hcomp ψp j) χp (eqToHom eL) (eqToHom eR) :=
    TwoCell.Corresponds.eqToHom _ _ _ _ fun _ _ => rfl
  have c₃ := TwoCell.Corresponds.associator χp χ hχp hχ x x' x''
  rw [split₁, split₂]
  exact c₁.comp (c₂.comp c₃)

/-- The comparisons for two summands correspond along exchanges. -/
theorem corresponds_compDisjUnionIso_braiding
    (φ : Relabelling (sumHom f f') (sumHom f' f)) (ψ : Relabelling (sumHom g g') (sumHom g' g))
    (χ : Relabelling (sumHom (f ≫ g) (f' ≫ g')) (sumHom (f' ≫ g') (f ≫ g)))
    (hφ : EqOn φ.toFun (Prod.map _root_.id pointTags.braidMap)
      (sumHom f f').toSubmanifold.carrier)
    (hψ : EqOn ψ.toFun (Prod.map _root_.id pointTags.braidMap)
      (sumHom g g').toSubmanifold.carrier)
    (hχ : EqOn χ.toFun (Prod.map _root_.id pointTags.braidMap)
      (sumHom (f ≫ g) (f' ≫ g')).toSubmanifold.carrier) :
    TwoCell.Corresponds (φ.hcomp ψ (Relabelling.eqOn_junction_of_position φ ψ hφ hψ)) χ
      (compDisjUnionIso f f' g g').inv (compDisjUnionIso f' f g' g).inv := by
  set L := max (length f) (length f')
  set K := max (length g) (length g')
  let F : X ⟶ Y := MooreBordism.withLength f L (le_max_left _ _)
  let F' : X' ⟶ Y' := MooreBordism.withLength f' L (le_max_right _ _)
  let G : Y ⟶ Z := MooreBordism.withLength g K (le_max_left _ _)
  let G' : Y' ⟶ Z' := MooreBordism.withLength g' K (le_max_right _ _)
  let φp : Relabelling (sumHom F F') (sumHom F' F) :=
    φ.reshape rfl rfl rfl (le_max_left L L)
  let ψp : Relabelling (sumHom G G') (sumHom G' G) :=
    ψ.reshape rfl rfl rfl (le_max_left K K)
  have hi : ∀ {A B : BordismPoints ε} {x y : A ⟶ B} (i : x ≅ y) (q : x = y),
      i.hom = eqToHom q → i.inv = eqToHom q.symm := fun i q hq => by
    rw [← cancel_epi i.hom, Iso.hom_inv_id, hq, eqToHom_trans, eqToHom_refl]
  have eL := hi _ _ (compDisjUnionIso_hom_of_length_eq (f := F) (f' := F') (g := G) (g' := G')
    rfl rfl)
  have eR := hi _ _ (compDisjUnionIso_hom_of_length_eq (f := F') (f' := F) (g := G') (g' := G)
    rfl rfl)
  let j := Relabelling.eqOn_junction_of_position φp ψp hφ hψ
  let χp := (Relabelling.ofEq (disjUnion_comp_eq F F' G G' rfl).symm).trans
    ((φp.hcomp ψp j).trans (Relabelling.ofEq (disjUnion_comp_eq F' F G' G rfl)))
  have hχp : EqOn χp.toFun (Prod.map _root_.id pointTags.braidMap)
      (sumHom (F ≫ G) (F' ≫ G')).toSubmanifold.carrier := fun p hp =>
    Relabelling.eqOn_hcomp_position φp ψp hφ hψ j
      ((Relabelling.ofEq (disjUnion_comp_eq F F' G G' rfl).symm).isSignedMap_toFun.1 hp)
  let a : f ⟶ F := TwoCell.ofShapeEq rfl
  let a' : f' ⟶ F' := TwoCell.ofShapeEq rfl
  let b : g ⟶ G := TwoCell.ofShapeEq rfl
  let b' : g' ⟶ G' := TwoCell.ofShapeEq rfl
  let x : F ≫ G ⟶ f ≫ g :=
    TwoCell.hcomp (TwoCell.ofShapeEq rfl : F ⟶ f) (TwoCell.ofShapeEq rfl : G ⟶ g)
  let x' : F' ≫ G' ⟶ f' ≫ g' :=
    TwoCell.hcomp (TwoCell.ofShapeEq rfl : F' ⟶ f') (TwoCell.ofShapeEq rfl : G' ⟶ g')
  have hx : ∀ {A B C : BordismPoints ε} {u U : A ⟶ B} {v V : B ⟶ C}
      (h : u.toSubmanifold = U.toSubmanifold) (k : v.toSubmanifold = V.toSubmanifold),
      (TwoCell.hcomp (TwoCell.ofShapeEq h) (TwoCell.ofShapeEq k) : u ≫ v ⟶ U ≫ V) ≫
        (TwoCell.hcomp (TwoCell.ofShapeEq h.symm) (TwoCell.ofShapeEq k.symm) : U ≫ V ⟶ u ≫ v) =
        𝟙 (u ≫ v) := by
    intro A B C u U v V h k
    refine (TwoCell.hcomp_comp _ _ _ _).symm.trans ?_
    rw [shapeIso_comp_inv u U h, shapeIso_comp_inv v V k]
    exact TwoCell.hcomp_id u v
  have ex : (TwoCell.hcomp a b : f ≫ g ⟶ F ≫ G) ≫ x = 𝟙 (f ≫ g) := 
    hx (u := f) (U := F) (v := g) (V := G) rfl rfl
  have ex' : (TwoCell.hcomp a' b' : f' ≫ g' ⟶ F' ≫ G') ≫ x' = 𝟙 (f' ≫ g') := 
    hx (u := f') (U := F') (v := g') (V := G') rfl rfl
  have split₁ : (compDisjUnionIso f f' g g').inv =
      (TwoCell.hcomp (sumHom₂ a a') (sumHom₂ b b') :
        (sumHom f f') ≫ (sumHom g g') ⟶ (sumHom F F') ≫ (sumHom G G')) ≫
        (compDisjUnionIso F F' G G').inv ≫ sumHom₂ x x' := by
    rw [reassoc_of% (compDisjUnionIso_inv_naturality a a' b b'), ← sumHom₂_comp, ex, ex',
      sumHom₂_id, Category.comp_id]
  have split₂ : (compDisjUnionIso f' f g' g).inv =
      (TwoCell.hcomp (sumHom₂ a' a) (sumHom₂ b' b) :
        (sumHom f' f) ≫ (sumHom g' g) ⟶ (sumHom F' F) ≫ (sumHom G' G)) ≫
        (compDisjUnionIso F' F G' G).inv ≫ sumHom₂ x' x := by
    rw [reassoc_of% (compDisjUnionIso_inv_naturality a' a b' b), ← sumHom₂_comp, ex, ex',
      sumHom₂_id, Category.comp_id]
  have c₁ := (TwoCell.Corresponds.braiding φ φp hφ hφ a a').hcomp
    (TwoCell.Corresponds.braiding ψ ψp hψ hψ b b')
    (Relabelling.eqOn_junction_of_position φ ψ hφ hψ) j
    (Relabelling.eqOn_junction_of_position φp ψ hφ hψ)
  have c₂ : TwoCell.Corresponds (φp.hcomp ψp j) χp
      (eqToHom (disjUnion_comp_eq F F' G G' rfl)) (eqToHom (disjUnion_comp_eq F' F G' G rfl)) :=
    TwoCell.Corresponds.eqToHom _ _ _ _ fun _ _ => rfl
  have c₃ := TwoCell.Corresponds.braiding χp χ hχp hχ x x'
  rw [split₁, split₂, eL, eR]
  exact c₁.comp (c₂.comp c₃)

/-- Cylinders on the empty object split the unit at two identities. -/
theorem leftUnitor_eq_cylinders (E : BordismPoints ε) {a b : ℝ} (ha : 0 ≤ a) (hb : 0 ≤ b) :
    (TwoCell.hcomp
        (TwoCell.ofShapeEq (M := (𝟙 E : E ⟶ E)) (N := idOfLength E a ha) rfl)
        (TwoCell.ofShapeEq (M := (𝟙 E : E ⟶ E)) (N := idOfLength E b hb) rfl) :
        (𝟙 E : E ⟶ E) ≫ 𝟙 E ⟶ (idOfLength E a ha : E ⟶ E) ≫ (idOfLength E b hb : E ⟶ E)) ≫
      TwoCell.ofShapeEq (N := (𝟙 E : E ⟶ E)) (idOfLength_comp_toSubmanifold E ha hb) =
      (λ_ (𝟙 E)).hom := by
  refine (congrArg (· ≫ _) (TwoCell.hcomp_ofShapeEq_idOfLength E le_rfl ha le_rfl hb)).trans ?_
  exact (TwoCell.ofShapeEq_trans _ _).trans
    (TwoCell.eqToHom_eq_ofShapeEq (MooreBordism.id_comp (MooreBordism.id E))).symm

/-- The comparison next to the empty object on the left corresponds to an identity. -/
theorem corresponds_compTensorLeft
    (φ : Relabelling (sumHom (𝟙 (BordismPoints.empty (ε := ε))) f) f)
    (ψ : Relabelling (sumHom (𝟙 (BordismPoints.empty (ε := ε))) g) g)
    (χ : Relabelling (sumHom (𝟙 (BordismPoints.empty (ε := ε))) (f ≫ g)) (f ≫ g))
    (hφ : EqOn φ.toFun (Prod.map _root_.id (pointTags.desc _root_.id _root_.id))
      (sumHom (𝟙 (BordismPoints.empty (ε := ε))) f).toSubmanifold.carrier)
    (hψ : EqOn ψ.toFun (Prod.map _root_.id (pointTags.desc _root_.id _root_.id))
      (sumHom (𝟙 (BordismPoints.empty (ε := ε))) g).toSubmanifold.carrier)
    (hχ : EqOn χ.toFun (Prod.map _root_.id (pointTags.desc _root_.id _root_.id))
      (sumHom (𝟙 (BordismPoints.empty (ε := ε))) (f ≫ g)).toSubmanifold.carrier) :
    TwoCell.Corresponds (φ.hcomp ψ (Relabelling.eqOn_junction_of_position φ ψ hφ hψ)) χ
      ((compDisjUnionIso (𝟙 (BordismPoints.empty (ε := ε))) f (𝟙 BordismPoints.empty) g).inv ≫
        sumHom₂ (λ_ (𝟙 BordismPoints.empty)).hom (𝟙 (f ≫ g)))
      (𝟙 (f ≫ g)) := by
  let E := BordismPoints.empty (ε := ε)
  have ha := length_nonneg f
  have hb := length_nonneg g
  let CF : E ⟶ E := idOfLength E (length f) ha
  let CG : E ⟶ E := idOfLength E (length g) hb
  let a : (𝟙 E : E ⟶ E) ⟶ CF := TwoCell.ofShapeEq rfl
  let b : (𝟙 E : E ⟶ E) ⟶ CG := TwoCell.ofShapeEq rfl
  let y : CF ≫ CG ⟶ 𝟙 E := TwoCell.ofShapeEq (idOfLength_comp_toSubmanifold E ha hb)
  let φp : Relabelling (sumHom CF f) f :=
    φ.reshape rfl rfl (max_self _) (max_le_max ha le_rfl)
  let ψp : Relabelling (sumHom CG g) g :=
    ψ.reshape rfl rfl (max_self _) (max_le_max hb le_rfl)
  let j := Relabelling.eqOn_junction_of_position φp ψp hφ hψ
  have e := disjUnion_comp_eq CF f CG g rfl
  have hi : (compDisjUnionIso CF f CG g).inv = eqToHom e := by
    rw [← cancel_epi (compDisjUnionIso CF f CG g).hom, Iso.hom_inv_id,
      compDisjUnionIso_hom_of_length_eq (f := CF) (f' := f) (g := CG) (g' := g) rfl rfl,
          eqToHom_trans, eqToHom_refl]
  let χp : Relabelling (sumHom (CF ≫ CG) (f ≫ g)) (f ≫ g) :=
    (Relabelling.ofEq e.symm).trans (φp.hcomp ψp j)
  have hχp : EqOn χp.toFun (Prod.map _root_.id (pointTags.desc _root_.id _root_.id))
      (sumHom (CF ≫ CG) (f ≫ g)).toSubmanifold.carrier := fun p hp =>
    Relabelling.eqOn_hcomp_position φp ψp hφ hψ j
      ((Relabelling.ofEq e.symm).isSignedMap_toFun.1 hp)
  have one : ∀ {A B : BordismPoints ε} (u : A ⟶ B), 𝟙 u = TwoCell.ofShapeEq (Eq.refl _) :=
    fun u => TwoCell.eqToHom_eq_ofShapeEq (Eq.refl u)
  have split : (compDisjUnionIso (𝟙 E) f (𝟙 E) g).inv ≫
        sumHom₂ (λ_ (𝟙 E)).hom (𝟙 (f ≫ g)) =
      (TwoCell.hcomp (sumHom₂ a (𝟙 f)) (sumHom₂ b (𝟙 g)) :
        (sumHom (𝟙 E) f) ≫ (sumHom (𝟙 E) g) ⟶ (sumHom CF f) ≫ (sumHom CG g)) ≫
        eqToHom e ≫ sumHom₂ y (𝟙 (f ≫ g)) := by
    rw [← hi, ← Category.assoc _ _ (sumHom₂ y (𝟙 (f ≫ g))),
      compDisjUnionIso_inv_naturality, Category.assoc, ← sumHom₂_comp]
    exact congrArg₂ (fun z w => _ ≫ sumHom₂ z w) (leftUnitor_eq_cylinders E ha hb).symm
      ((Category.comp_id _).trans (TwoCell.hcomp_id f g)).symm
  have ca : TwoCell.Corresponds φ φp (sumHom₂ a (𝟙 f)) (𝟙 f) := by
    rw [one f, show sumHom₂ a (TwoCell.ofShapeEq (Eq.refl (f.toSubmanifold))) =
      TwoCell.ofShapeEq (M := sumHom (𝟙 E) f) (N := sumHom CF f) rfl from
        TwoCell.disjUnion_ofShapeEq (M := MooreBordism.id E) (N := CF) (M' := f) (N' := f)
          rfl rfl]
    exact TwoCell.Corresponds.ofShapeEq φ φp _ _ fun _ _ => rfl
  have cb : TwoCell.Corresponds ψ ψp (sumHom₂ b (𝟙 g)) (𝟙 g) := by
    rw [one g, show sumHom₂ b (TwoCell.ofShapeEq (Eq.refl (g.toSubmanifold))) =
      TwoCell.ofShapeEq (M := sumHom (𝟙 E) g) (N := sumHom CG g) rfl from
        TwoCell.disjUnion_ofShapeEq (M := MooreBordism.id E) (N := CG) (M' := g) (N' := g)
          rfl rfl]
    exact TwoCell.Corresponds.ofShapeEq ψ ψp _ _ fun _ _ => rfl
  have c₁ := ca.hcomp cb (Relabelling.eqOn_junction_of_position φ ψ hφ hψ) j
    (Relabelling.eqOn_junction_of_position φp ψ hφ hψ)
  rw [TwoCell.hcomp_id f g] at c₁
  have c₂ : TwoCell.Corresponds (φp.hcomp ψp j) χp (eqToHom e) (𝟙 (f ≫ g)) :=
    TwoCell.Corresponds.eqToHom _ _ e rfl fun _ _ => rfl
  have c₃ : TwoCell.Corresponds χp χ (sumHom₂ y (𝟙 (f ≫ g))) (𝟙 (f ≫ g)) := by
    rw [one (f ≫ g), show sumHom₂ y (TwoCell.ofShapeEq (Eq.refl (f ≫ g : X ⟶ Z).toSubmanifold)) =
      TwoCell.ofShapeEq (M := sumHom (CF ≫ CG) (f ≫ g)) (N := sumHom (𝟙 E) (f ≫ g))
        (congrArg (fun A => pointTags.prodId.union A (f ≫ g : X ⟶ Z).toSubmanifold)
          (idOfLength_comp_toSubmanifold E ha hb)) from
        TwoCell.disjUnion_ofShapeEq (idOfLength_comp_toSubmanifold E ha hb) rfl]
    refine TwoCell.Corresponds.ofShapeEq χp χ _ _ fun p hp => (hχp hp).trans (hχ ?_).symm
    exact (congrArg (fun A => p ∈ (pointTags.prodId.union A
      (f ≫ g : X ⟶ Z).toSubmanifold).carrier) (idOfLength_comp_toSubmanifold E ha hb)).mp hp
  rw [split]
  have key := c₁.comp (c₂.comp c₃)
  erw [Category.comp_id, Category.comp_id] at key
  exact key

/-- An identity corresponds to the comparison next to the empty object on the right. -/
theorem corresponds_compTensorRight
    (φ : Relabelling f (sumHom f (𝟙 (BordismPoints.empty (ε := ε)))))
    (ψ : Relabelling g (sumHom g (𝟙 (BordismPoints.empty (ε := ε)))))
    (χ : Relabelling (f ≫ g) (sumHom (f ≫ g) (𝟙 (BordismPoints.empty (ε := ε)))))
    (hφ : EqOn φ.toFun (Prod.map _root_.id pointTags.left.toFun) f.toSubmanifold.carrier)
    (hψ : EqOn ψ.toFun (Prod.map _root_.id pointTags.left.toFun) g.toSubmanifold.carrier)
    (hχ : EqOn χ.toFun (Prod.map _root_.id pointTags.left.toFun)
      (f ≫ g : X ⟶ Z).toSubmanifold.carrier) :
    TwoCell.Corresponds (φ.hcomp ψ (Relabelling.eqOn_junction_of_position φ ψ hφ hψ)) χ
      (𝟙 (f ≫ g))
      ((compDisjUnionIso f (𝟙 (BordismPoints.empty (ε := ε))) g (𝟙 BordismPoints.empty)).inv ≫
        sumHom₂ (𝟙 (f ≫ g)) (λ_ (𝟙 BordismPoints.empty)).hom) := by
  let E := BordismPoints.empty (ε := ε)
  have ha := length_nonneg f
  have hb := length_nonneg g
  let CF : E ⟶ E := idOfLength E (length f) ha
  let CG : E ⟶ E := idOfLength E (length g) hb
  let a : (𝟙 E : E ⟶ E) ⟶ CF := TwoCell.ofShapeEq rfl
  let b : (𝟙 E : E ⟶ E) ⟶ CG := TwoCell.ofShapeEq rfl
  let y : CF ≫ CG ⟶ 𝟙 E := TwoCell.ofShapeEq (idOfLength_comp_toSubmanifold E ha hb)
  let φp : Relabelling f (sumHom f CF) := φ.reshape rfl rfl (max_self _).symm le_rfl
  let ψp : Relabelling g (sumHom g CG) := ψ.reshape rfl rfl (max_self _).symm le_rfl
  let j := Relabelling.eqOn_junction_of_position φp ψp hφ hψ
  have e := disjUnion_comp_eq f CF g CG rfl
  have hi : (compDisjUnionIso f CF g CG).inv = eqToHom e := by
    rw [← cancel_epi (compDisjUnionIso f CF g CG).hom, Iso.hom_inv_id,
      compDisjUnionIso_hom_of_length_eq (f := f) (f' := CF) (g := g) (g' := CG) rfl rfl,
      eqToHom_trans, eqToHom_refl]
  let χp : Relabelling (f ≫ g) (sumHom (f ≫ g) (CF ≫ CG)) :=
    (φp.hcomp ψp j).trans (Relabelling.ofEq e)
  have hχp : EqOn χp.toFun (Prod.map _root_.id pointTags.left.toFun)
      (f ≫ g : X ⟶ Z).toSubmanifold.carrier := fun p hp =>
    Relabelling.eqOn_hcomp_position φp ψp hφ hψ j hp
  have one : ∀ {A B : BordismPoints ε} (u : A ⟶ B), 𝟙 u = TwoCell.ofShapeEq (Eq.refl _) :=
    fun u => TwoCell.eqToHom_eq_ofShapeEq (Eq.refl u)
  have split : (compDisjUnionIso f (𝟙 E) g (𝟙 E)).inv ≫
        sumHom₂ (𝟙 (f ≫ g)) (λ_ (𝟙 E)).hom =
      (TwoCell.hcomp (sumHom₂ (𝟙 f) a) (sumHom₂ (𝟙 g) b) :
        (sumHom f (𝟙 E)) ≫ (sumHom g (𝟙 E)) ⟶ (sumHom f CF) ≫ (sumHom g CG)) ≫
        eqToHom e ≫ sumHom₂ (𝟙 (f ≫ g)) y := by
    rw [← hi, ← Category.assoc _ _ (sumHom₂ (𝟙 (f ≫ g)) y),
      compDisjUnionIso_inv_naturality, Category.assoc, ← sumHom₂_comp]
    exact congrArg₂ (fun z w => _ ≫ sumHom₂ z w)
      ((Category.comp_id _).trans (TwoCell.hcomp_id f g)).symm
      (leftUnitor_eq_cylinders E ha hb).symm
  have ca : TwoCell.Corresponds φ φp (𝟙 f) (sumHom₂ (𝟙 f) a) := by
    rw [one f, show sumHom₂ (TwoCell.ofShapeEq (Eq.refl f.toSubmanifold)) a =
      TwoCell.ofShapeEq (M := sumHom f (𝟙 E)) (N := sumHom f CF) rfl from
        TwoCell.disjUnion_ofShapeEq (M := f) (N := f) (M' := MooreBordism.id E) (N' := CF)
          rfl rfl]
    exact TwoCell.Corresponds.ofShapeEq φ φp _ _ fun _ _ => rfl
  have cb : TwoCell.Corresponds ψ ψp (𝟙 g) (sumHom₂ (𝟙 g) b) := by
    rw [one g, show sumHom₂ (TwoCell.ofShapeEq (Eq.refl g.toSubmanifold)) b =
      TwoCell.ofShapeEq (M := sumHom g (𝟙 E)) (N := sumHom g CG) rfl from
        TwoCell.disjUnion_ofShapeEq (M := g) (N := g) (M' := MooreBordism.id E) (N' := CG)
          rfl rfl]
    exact TwoCell.Corresponds.ofShapeEq ψ ψp _ _ fun _ _ => rfl
  have c₁ := ca.hcomp cb (Relabelling.eqOn_junction_of_position φ ψ hφ hψ) j
    (Relabelling.eqOn_junction_of_position φp ψ hφ hψ)
  rw [TwoCell.hcomp_id f g] at c₁
  have c₂ : TwoCell.Corresponds (φp.hcomp ψp j) χp (𝟙 (f ≫ g)) (eqToHom e) :=
    TwoCell.Corresponds.eqToHom _ _ rfl e fun _ _ => rfl
  have c₃ : TwoCell.Corresponds χp χ (𝟙 (f ≫ g)) (sumHom₂ (𝟙 (f ≫ g)) y) := by
    rw [one (f ≫ g), show sumHom₂ (TwoCell.ofShapeEq (Eq.refl (f ≫ g : X ⟶ Z).toSubmanifold)) y =
      TwoCell.ofShapeEq (M := sumHom (f ≫ g) (CF ≫ CG)) (N := sumHom (f ≫ g) (𝟙 E))
        (congrArg (pointTags.prodId.union (f ≫ g : X ⟶ Z).toSubmanifold)
          (idOfLength_comp_toSubmanifold E ha hb)) from
        TwoCell.disjUnion_ofShapeEq rfl (idOfLength_comp_toSubmanifold E ha hb)]
    exact TwoCell.Corresponds.ofShapeEq χp χ _ _ fun p hp => (hχp hp).trans (hχ hp).symm
  rw [split]
  have key := c₁.comp (c₂.comp c₃)
  erw [Category.comp_id, Category.comp_id] at key
  exact key

end BordismPoints

end Canon
