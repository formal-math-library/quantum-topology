/-
The values of pants after an exchange of the legs.
-/
import Canon.Lemmas.ShortProofs.TuraevViro.GeneratorValues.PantsValue
import Canon.TuraevViro.ExtendedTheory.Proofs.Surfaces.Planar.BraidMoved
import Canon.TuraevViro.ExtendedTheory.Proofs.Surfaces.Planar.BraidSurfaceValue

/-!
# The values of pants after an exchange of the legs

A map isotopic to the sloping half twist carries the band along the circles and the arcs `0`, `1`
to the band of the same shape along the circles and the arcs `1`, `2`, whose values differ from
those of the band along `0`, `1` by the braiding.  So the values of pants of the image of a state,
with the colours of the legs exchanged, are those of the state followed by the braiding.

## Main results

* `ShortProofs.TuraevViroExtended.IsBraidOrdered.exists_pantsValue_exchange`: **the exchange.**
-/

open Function Set BordismB TuraevViro TuraevViro.Surfaces
open ShortProofs.TuraevViroExtended.Pieces (IsRelabelling)
open scoped Manifold ContDiff

universe w v u

noncomputable section

namespace ShortProofs.TuraevViroExtended

open CategoryTheory hiding SimpleClass
open MonoidalCategory Autonomous TensorCat StringNet TreeShape
open _root_.TuraevViro.Excision (leftDualColours)

attribute [local instance] TensorCat.centerPreadditive TensorCat.centerLinear

variable {k : Type w} [Field k] [IsAlgClosed k] {C : Type u} [Category.{v} C] [Preadditive C]
  [Linear k C] [MonoidalCategory C] [MonoidalPreadditive C] [MonoidalLinear k C]
  [RigidCategory C] [PivotalCategoryB C] [IsSpherical C] [IsFusion k C]

omit [Preadditive C] [MonoidalPreadditive C] [PivotalCategoryB C] [IsSpherical C] in
/-- The identifications of a disc with its tree colour agree for equal colours. -/
theorem eqToHom_comp_leafColourIso {A A' B B' Z : DrinfeldCenter C} (hA : A = A') (h : B' = A')
    (hB : B = B') (a : A' ≅ Z)
    (h' : treeColour (some (ᘁA : DrinfeldCenter C)) = treeColour (some (ᘁB : DrinfeldCenter C))) :
    eqToHom h' ≫ (leafColourIso B).hom ≫ (eqToIso hB ≪≫ eqToIso h ≪≫ a).hom =
      (leafColourIso A).hom ≫ (eqToIso hA ≪≫ a).hom := by
  subst hA h hB
  rw [eqToIso_refl, Iso.refl_trans, Iso.refl_trans]
  exact Category.id_comp _

variable {W X : BordismB (circle.sum circle) circle} {ι : W.carrier → ℂ} {κ : X.carrier → ℂ}
  {κ₀ : Type} [Fintype κ₀] {qm : κ₀ → (circle.sum (circle.sum circle).reverse).carrier}
  {γ : Fin 3 → ℝ → W.bendIn.carrier} {n : ℕ} {hN : 2 < n + 1}
  {U : SurfaceTriangulation false W.bendIn qm}
  {φ : Fin (3 * (n + 1)) → Fin U.triangulation.numVertices}
  {v : Fin 3 → ℕ → Fin U.triangulation.numVertices} {p : Fin U.triangulation.numVertices → ℂ}
  {P : Fin 6 → Fin (n + 1) → U.triangulation.complex.toPreAbstractSimplicialComplex.Dart}

open Classical in
/-- **The values of pants after an exchange of the legs.**  For a class isotopic to the sloping
half twist and values of pants `Φ` on the surface there is a surface on the target, carried from
it by the exchange of the legs, such that the values of pants with the exchanged colours of the
image of a state, read on the source, are those of the state followed by the braiding. -/
theorem IsBraidOrdered.exists_pantsValue_exchange (hord : IsBraidOrdered p hN φ v)
    (h : IsStandardPants W ι) (hκ : X.IsPlanarEmbedding κ) (hr : range κ = pantsAt (1 / 4))
    (r : {r : SimpleClass C → k // (∀ i, r i ^ 2 • 𝟙 (𝟙_ C) = PivotalCategoryB.dim i.out) ∧
      (∀ i, r (SimpleClass.dual k i) = r i) ∧ r (SimpleClass.unit k C) = 1})
    (D : {D : k // TensorCat.IsGlobalDimension k C D}) (hD : D.1 ≠ 0) (hU : U.IsChordFree)
    (q : CollarDiffeo W.bendIn X.bendIn)
    (L : W.bendIn.carrier ≃ₘ^∞⟮𝓡∂ (1 + 1), 𝓡∂ (1 + 1)⟯ X.bendIn.carrier)
    (hLo : W.bendIn.orientation.Preserves X.bendIn.orientation L)
    (hL : ∀ x, κ (L x) = slopingHalfTwist (ι x))
    (hfix : ∀ y, L (W.bendIn.outCollar (⟨0, le_rfl⟩, y)) = X.bendIn.outCollar (⟨0, le_rfl⟩, y))
    (G : unitInterval → X.bendIn.carrier → X.bendIn.carrier)
    (hG : Continuous fun z : unitInterval × X.bendIn.carrier => G z.1 z.2)
    (hbij : ∀ t, Bijective (G t)) (h0 : ∀ z, G 0 z = z)
    (hcirc : ∀ t y, G t (X.bendIn.outCollar (⟨0, le_rfl⟩, y)) =
      X.bendIn.outCollar (⟨0, le_rfl⟩, y))
    (h1 : ∀ z, G 1 (q z) = L z)
    (e : κ₀ ≃ Fin 3) (hq : ∀ x, qm x = pantsLoops (e x) 0)
    (hγ : ∀ i, ∀ t ∈ Icc (0 : ℝ) 1, braidArc i t = ι (γ i t))
    (hends : ∀ i, γ i 0 = W.bendIn.outCollar (⟨0, le_rfl⟩, pantsLoops 0 0) ∧
      γ i 1 = W.bendIn.outCollar (⟨0, le_rfl⟩, pantsLoops (![2, 1, 2] i) 0))
    (hcut : IsCutThrough U pantsLoops γ (n + 1) φ v) (hstr : IsStraight U.triangulation p)
    (hP : ∀ a b c, a ≠ b → a ≠ c → b ≠ c → {a, b, c} ∈ U.triangulation.faces →
      (U.triangulation.IsPositiveOrdering W.bendIn.orientation ![a, b, c] ↔ 0 < area p a b c))
    (halike : ∀ i i' a, a < n + 1 → (v i a < v i (a + 1) ↔ v i' a < v i' (a + 1)))
    (hP' : ∀ a, (P 0 a).1 = (φ (finProdFinEquiv (0, a)), φ (finProdFinEquiv (0, stepSucc a))) ∧
      (P 1 a).1 = (φ (finProdFinEquiv (1, stepSucc a.rev)), φ (finProdFinEquiv (1, a.rev))) ∧
      (P 2 a).1 = (φ (finProdFinEquiv (2, stepSucc a.rev)), φ (finProdFinEquiv (2, a.rev))) ∧
      (P 3 a).1 = (v 0 a, v 0 (a + 1)) ∧ (P 4 a).1 = (v 1 a, v 1 (a + 1)) ∧
      (P 5 a).1 = (v 2 a, v 2 (a + 1)))
    (Y : κ₀ → Center C) {y Lt Rt : DrinfeldCenter C}
    (a : (Y (e.symm 0) : DrinfeldCenter C) ≅ y) (b : (Y (e.symm 1) : DrinfeldCenter C) ≅ Lt)
    (c : (Y (e.symm 2) : DrinfeldCenter C) ≅ Rt)
    {Φ : LinearMap.range (U.closure.projector k Y ⟨r.1, r.2.1⟩) →ₗ[k]
      (𝟙_ (DrinfeldCenter C) ⟶ y ⊗ (Lt ⊗ Rt))}
    (hΦ : IsPantsValue ⟨r.1, r.2.1⟩ D.1⁻¹ U.closure Y (spineEdges U φ v {0, 1})
      (fun i => P (![4, 3, 1, 2, 0] i)) (e.symm 0) (e.symm 1) (e.symm 2) a b c Φ) :
    let ε : κ₀ ≃ κ₀ := (e.trans (Equiv.swap 1 2)).trans e.symm
    ∃ (J : W.bendIn.carrier ≃ₘ^∞⟮𝓡∂ (1 + 1), 𝓡∂ (1 + 1)⟯ X.bendIn.carrier)
      (U'' : SurfaceTriangulation false X.bendIn qm)
      (τ : Fin U.triangulation.numVertices ≃ Fin U''.triangulation.numVertices)
      (hrel : IsRelabelling U.closure U''.closure τ ε),
      (W.bendIn.orientation.Preserves X.bendIn.orientation J ∧ (∀ x, κ (J x) = ι x) ∧
        ∀ a t, J (W.bendIn.outCollar (⟨0, le_rfl⟩, pantsLoops a t)) =
          X.bendIn.outCollar (⟨0, le_rfl⟩, pantsLoops (Equiv.swap 1 2 a) t)) ∧
      ((∀ s, s.image τ ∈ U''.triangulation.faces ↔ s ∈ U.triangulation.faces) ∧
        ∀ (z : U.triangulation.complex.stdRealization)
          (z' : U''.triangulation.complex.stdRealization),
          (∀ u, (z' : Fin U''.triangulation.numVertices → ℝ) (τ u) =
            (z : Fin U.triangulation.numVertices → ℝ) u) →
          U''.triangulation.toHomeomorph z' = J (U.triangulation.toHomeomorph z)) ∧
      (∃ φ'' v'', IsCutThrough U'' pantsLoops (fun i => J ∘ γ i) (n + 1) φ'' v'') ∧
      ∀ {Φ₂ : LinearMap.range (U.closure.projector k (Y ∘ ε) ⟨r.1, r.2.1⟩) →ₗ[k]
          (𝟙_ (DrinfeldCenter C) ⟶ y ⊗ (Rt ⊗ Lt))},
        IsPantsValue ⟨r.1, r.2.1⟩ D.1⁻¹ U.closure (Y ∘ ε) (spineEdges U φ v {0, 1})
          (fun i => P (![4, 3, 1, 2, 0] i)) (e.symm 0) (e.symm 1) (e.symm 2)
          (eqToIso (congrArg Y (show ε (e.symm 0) = e.symm 0 by
            simp [ε, Equiv.swap_apply_def])) ≪≫ a)
          (eqToIso (congrArg Y (show ε (e.symm 1) = e.symm 2 by
            simp [ε])) ≪≫ c)
          (eqToIso (congrArg Y (show ε (e.symm 2) = e.symm 1 by
            simp [ε])) ≪≫ b) Φ₂ →
        ∀ (Wc : TwoBordism W.bendIn X.bendIn),
          TwoBordism.Class.mk Wc = TwoBordism.Class.ofDiffeo q →
          ∀ (K : CobordismTriangulation Wc U U'')
            (x : LinearMap.range (U.closure.projector k Y ⟨r.1, r.2.1⟩))
            (x₂ : LinearMap.range (U.closure.projector k (Y ∘ ε) ⟨r.1, r.2.1⟩)),
            x₂.1 = (hrel.relabel k Y ⟨r.1, r.2.1⟩).symm (K.relative.map k Y r D x.1) →
            Φ₂ x₂ = Φ x ≫ (y ◁ (β_ Lt Rt).hom) := by
  intro ε
  obtain ⟨Rm, _, S, j, hband, hs, pair, b₀, b₁, A₁, A₂, CL, CR, CU, hy, hL', hR', hrim, hpaths,
    hpair, hpair', hb₁, hΦ⟩ := hΦ
  obtain ⟨J, U'', τ, ε', hrel, f₀, j₂, hJ, ⟨hε, hfaces, hpt⟩, hcut'', ⟨hf₀φ, hf₀v, hj₂⟩, h₂, hs₂,
      hval⟩ :=
    hord.exists_bandFunctional_exchange Y r D h hκ hr hD hU q L hLo hL hfix G hG hbij h0 hcirc h1
      e hq hγ hends hcut hstr hP halike (σ := fun i => i) hband hs
  obtain rfl : ε' = ε := Equiv.ext fun x => e.injective ((hε x).trans (e.apply_symm_apply _).symm)
  refine ⟨J, U'', τ, hrel, hJ, ⟨hfaces, hpt⟩, hcut'', ?_⟩
  rintro Φ₂ ⟨Rm', _, S', j', hband', hs', pair', b₀', b₁', A₁', A₂', CL', CR', CU', hy', hL'',
    hR'', hrim', hpaths', hpair₂, hpair₂', hb₁', hΦ₂⟩ Wc hW K x x₂ hx₂
  have hap := isApart_braid h hγ hends n.succ_pos hcut
  obtain ⟨P₁, hP₁, hT, hY, hY', hbase, -, hspine⟩ :=
    hord.exists_braidPaths hcut hap hstr hP e hq
  obtain rfl : P₁ = P := funext fun i => funext fun t => Subtype.ext (by
    obtain ⟨p₀, p₁, p₂, p₃, p₄, p₅⟩ := hP₁ t
    obtain ⟨q₀, q₁, q₂, q₃, q₄, q₅⟩ := hP' t
    fin_cases i
    exacts [p₀.trans q₀.symm, p₁.trans q₁.symm, p₂.trans q₂.symm, p₃.trans q₃.symm,
      p₄.trans q₄.symm, p₅.trans q₅.symm])
  -- the exchange of the paths
  let σ : Fin 6 → Fin 6 := ![0, 2, 1, 4, 5, 5]
  have hmove : ∀ i, i ≠ 5 → ∀ t, (P₁ (σ i) t).1 = (f₀ (P₁ i t).1.1, f₀ (P₁ i t).1.2) := by
    intro i hi t
    obtain ⟨p₀, p₁, p₂, p₃, p₄, p₅⟩ := hP₁ t
    have ht : (t : ℕ) ≤ n + 1 ∧ (t : ℕ) + 1 ≤ n + 1 := by omega
    fin_cases i
    · show (P₁ 0 t).1 = (f₀ (P₁ 0 t).1.1, f₀ (P₁ 0 t).1.2)
      rw [p₀, hf₀φ, hf₀φ]
      rfl
    · show (P₁ 2 t).1 = (f₀ (P₁ 1 t).1.1, f₀ (P₁ 1 t).1.2)
      rw [p₂, p₁, hf₀φ, hf₀φ]
      rfl
    · show (P₁ 1 t).1 = (f₀ (P₁ 2 t).1.1, f₀ (P₁ 2 t).1.2)
      rw [p₂, p₁, hf₀φ, hf₀φ]
      rfl
    · show (P₁ 4 t).1 = (f₀ (P₁ 3 t).1.1, f₀ (P₁ 3 t).1.2)
      rw [p₄, p₃, hf₀v 0 (by simp) _ ht.1, hf₀v 0 (by simp) _ ht.2]
      rfl
    · show (P₁ 5 t).1 = (f₀ (P₁ 4 t).1.1, f₀ (P₁ 4 t).1.2)
      rw [p₅, p₄, hf₀v 1 (by simp) _ ht.1, hf₀v 1 (by simp) _ ht.2]
      rfl
    · exact absurd rfl hi
  have hlist : ∀ {l : List Rm} {i : Fin 6}, i ≠ 5 → l.map j = List.ofFn (P₁ i) →
      l.map j₂ = List.ofFn (P₁ (σ i)) := fun {l i} hi hl =>
    List.map_injective_iff.2 Subtype.val_injective (by
      have e' := congrArg (List.map fun d => (f₀ d.1.1, f₀ d.1.2)) hl
      simp only [List.map_map, List.map_ofFn, Function.comp_def] at e' ⊢
      simp only [hj₂, hmove i hi]
      exact e')
  have hnone : ∀ (Z : κ₀ → Center C) f, U.closure.colours Z f = none ↔ f ∈ range Sum.inl :=
    fun Z f => by
      rw [← setOf_colours_eq_none U.closure Z]
      rfl
  have hswap : ∀ d, (U.closure.toMap.flip d).1 = d.1.swap := fun _ => rfl
  have hpairj₂ : ∀ b, pair b ≠ b → U.closure.toMap.flip (j₂ b) = j₂ (pair b) := fun b hb => by
    have e' : (j (pair b)).1 = (j b).1.swap := congrArg Subtype.val (hpair b hb).symm
    exact Subtype.ext (by rw [hswap, hj₂, hj₂, e', Prod.swap_prod_mk, Prod.fst_swap, Prod.snd_swap])
  have hpairj₂' : ∀ b, pair b = b →
      U.closure.colours (Y ∘ ε) (U.closure.toMap.face (U.closure.toMap.flip (j₂ b))) ≠ none := by
    intro b hb e'
    obtain ⟨i, hi, t, ht | ht⟩ :=
      (hspine {0, 1} 5 (Or.inl ⟨rfl, rfl⟩) (j b)).1 (hband.cutRim.edge_rim b)
    · have e₂ : j₂ b = P₁ (σ i) t := Subtype.ext (by rw [hmove i hi, hj₂, ht])
      rw [e₂, hnone, hY'] at e'
      have := hpair' b hb
      rw [ht, Ne, hnone, hY'] at this
      fin_cases i <;> simp [σ] at e' this hi
    · refine hpair' b hb ?_
      rw [ht, U.closure.toMap.flip_flip]
      exact (hnone _ _).2 (hY i t)
  rw [show List.ofFn (fun i => P₁ (![4, 3, 1, 2, 0] i)) = [P₁ 4, P₁ 3, P₁ 1, P₁ 2, P₁ 0] by
    simp [List.ofFn_succ]] at hpaths hpaths'
  simp only [List.map_cons, List.map_nil, List.cons.injEq, and_true] at hpaths
  obtain ⟨l₁, l₂, l₃, l₄, l₅⟩ := hpaths
  have hpaths₀ : [A₁, A₂, CL, CR, CU].map (List.map j₂) =
      ([5, 4, 2, 1, 0] : List (Fin 6)).map fun i => List.ofFn (P₁ i) := by
    simp only [List.map_cons, List.map_nil]
    rw [hlist (i := 4) (by decide) l₁, hlist (i := 3) (by decide) l₂,
      hlist (i := 1) (by decide) l₃, hlist (i := 2) (by decide) l₄,
      hlist (i := 0) (by decide) l₅]
    rfl
  obtain ⟨f, hf, hΦx⟩ := hΦ x
  obtain ⟨f', hf', hΦx'⟩ := hΦ₂ x₂
  have hf'' : IsBandTreeValue k ⟨r.1, r.2.1⟩ D.1⁻¹ S pair b₁ (rimSign pair [A₁, A₂])
      (rimSides S [A₁, A₂] [e.symm 1, e.symm 2, e.symm 0])
      (leaf (spike (leaf nil) (spike (leaf nil) nil)))
      (fun g θ => h₂.bandFunctional hs₂ g θ r.1 D.1⁻¹ x₂.1) _
      ((DrinfeldCenter.forget C).map f) := by
    have efun : (fun g θ => h₂.bandFunctional hs₂ g θ r.1 D.1⁻¹ x₂.1) =
        fun g θ => hband.bandFunctional hs g θ r.1 D.1⁻¹ x.1 := funext fun g => funext fun θ => by
      rw [hx₂]
      exact hval Wc hW K g θ x.1 x.2
    rw [efun]
    exact hf
  obtain ⟨e₀, e₁, e₂, hlaw⟩ := hT.pantsLegs_eq_comp_braiding_closure hN h e hγ hends hcut hY hY'
    hbase hspine (categoryDim_ne_zero k D.2 hD) ⟨r.1, r.2.1⟩ D.1⁻¹ r.2.2.1 (inv_ne_zero hD)
    h₂ hs₂ hrim hpaths₀ hpairj₂ hpairj₂' hb₁
    hband' hs' hrim' hpaths' hpair₂ hpair₂' hb₁' x₂.2
    _ _ hf'' hf'
  rw [hΦx, hΦx']
  refine DrinfeldCenter.hom_ext ?_
  refine (hlaw _ _ _).trans ?_
  congr 1
  refine congrArg _ ?_
  congr 2
  all_goals exact eqToHom_comp_leafColourIso _ _ _ _ _

end ShortProofs.TuraevViroExtended

end
