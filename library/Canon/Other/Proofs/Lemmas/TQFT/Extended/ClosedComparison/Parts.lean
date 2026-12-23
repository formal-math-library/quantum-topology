import Canon.Other.Proofs.Lemmas.TQFT.Extended.ClosedComparison.Vertical

/-!
# Closed 2-bordisms made of two parts

If signed maps of position and time carry two closed Moore bordisms disjointly onto a third, the
curve of the third is the sum of their curves; if they carry, keeping heights, two straight slabs
disjointly onto a third, its class is the sum of their classes, in bordisms without orientation
for any signs and in oriented bordisms for signs in `ℤˣ`.

## Main results

* `MooreBordism.exists_partsDiffeomorph`: the curves.
* `TwoBordism.IsStraight.slabHom_parts`, `TwoBordism.IsStraight.unorientedSlabHom_parts`: the
  classes of slabs.
-/

open Set Filter Topology Function CategoryTheory
open scoped Manifold ContDiff

noncomputable section

namespace Canon

open Canon.Manifold SignedSubmanifold

/-- The curve of a closed Moore bordism covered disjointly by signed maps of two others is the sum
of their curves. -/
theorem MooreBordism.exists_diffeomorph_parts {ε : Type} [InvolutiveNeg ε]
    {M M' M₁ : MooreBordism (BordismPoints.empty (ε := ε)) BordismPoints.empty}
    {τ τ' : ℝ × BordismAmbient → ℝ × BordismAmbient}
    {P P' : SignedSubmanifold ε 1 (ℝ × BordismAmbient)}
    (hτ : IsSignedMap τ M.toSubmanifold P) (hτ' : IsSignedMap τ' M'.toSubmanifold P')
    {O O' : Set (ℝ × BordismAmbient)} (hO : IsOpen O) (hO' : IsOpen O')
    (hagree : AgreeOn O P M₁.toSubmanifold) (hagree' : AgreeOn O' P' M₁.toSubmanifold)
    (hmem : ∀ q ∈ M.toSubmanifold.carrier, τ q ∈ O)
    (hmem' : ∀ q ∈ M'.toSubmanifold.carrier, τ' q ∈ O')
    (hinj : Injective τ) (hinj' : Injective τ')
    (hdisj : ∀ p ∈ M.toSubmanifold.carrier, ∀ q ∈ M'.toSubmanifold.carrier, τ p ≠ τ' q)
    (hcover : M₁.toSubmanifold.carrier ⊆
      τ '' M.toSubmanifold.carrier ∪ τ' '' M'.toSubmanifold.carrier) :
    ∃ e : (M.curve.disjointUnion M'.curve).carrier ≃ₘ^∞⟮𝓡 1, 𝓡 1⟯ M₁.curve.carrier,
      (∀ x, M₁.toSubmanifold.incl (e (.inl x)) = τ (M.toSubmanifold.incl x)) ∧
      ∀ x, M₁.toSubmanifold.incl (e (.inr x)) = τ' (M'.toSubmanifold.incl x) := by
  let l : M.toSubmanifold.Space → M₁.toSubmanifold.Space := fun x ↦
    M₁.toSubmanifold.point (τ (M.toSubmanifold.incl x))
      ((hagree _ (hmem _ (M.toSubmanifold.incl_mem x))).1.1 (hτ.1 (M.toSubmanifold.incl_mem x)))
  let r : M'.toSubmanifold.Space → M₁.toSubmanifold.Space := fun x ↦
    M₁.toSubmanifold.point (τ' (M'.toSubmanifold.incl x))
      ((hagree' _ (hmem' _ (M'.toSubmanifold.incl_mem x))).1.1
        (hτ'.1 (M'.toSubmanifold.incl_mem x)))
  have hl : ∀ x, M₁.toSubmanifold.incl (l x) = τ (M.toSubmanifold.incl x) := fun _ ↦ rfl
  have hr : ∀ x, M₁.toSubmanifold.incl (r x) = τ' (M'.toSubmanifold.incl x) := fun _ ↦ rfl
  have hls := fun x ↦ isLocalDiffeomorphAt_of_isSignedMap hτ hO (g := l) (fun p _ ↦ hl p)
    (hmem _ (M.toSubmanifold.incl_mem x))
  have hrs := fun x ↦ isLocalDiffeomorphAt_of_isSignedMap hτ' hO' (g := r) (fun p _ ↦ hr p)
    (hmem' _ (M'.toSubmanifold.incl_mem x))
  have hb : Bijective (Sum.elim l r) := by
    refine ⟨?_, fun z ↦ ?_⟩
    · rintro (x | x) (y | y) h <;> have h' := congrArg M₁.toSubmanifold.incl h
      · exact congrArg Sum.inl (M.toSubmanifold.incl_injective (hinj h'))
      · exact absurd h' (hdisj _ (M.toSubmanifold.incl_mem x) _ (M'.toSubmanifold.incl_mem y))
      · exact absurd h'.symm (hdisj _ (M.toSubmanifold.incl_mem y) _ (M'.toSubmanifold.incl_mem x))
      · exact congrArg Sum.inr (M'.toSubmanifold.incl_injective (hinj' h'))
    · rcases hcover (M₁.toSubmanifold.incl_mem z) with ⟨q, hq, hqz⟩ | ⟨q, hq, hqz⟩
      · exact ⟨.inl (M.toSubmanifold.point q hq), M₁.toSubmanifold.incl_injective hqz⟩
      · exact ⟨.inr (M'.toSubmanifold.point q hq), M₁.toSubmanifold.incl_injective hqz⟩
  exact ⟨Manifold.diffeomorphOfBijectiveLocal (Sum.elim l r) (fun z ↦ match z with
      | .inl x => (isLocalDiffeomorph_inl x).of_comp_right (hls x)
      | .inr x => (isLocalDiffeomorph_inr x).of_comp_right (hrs x)) hb, hl, hr⟩

/-- The oriented curve of a closed Moore bordism covered disjointly by signed maps of two others is
the sum of their oriented curves. -/
theorem MooreBordism.exists_partsDiffeomorph
    {M M' M₁ : MooreBordism (BordismPoints.empty (ε := ℤˣ)) BordismPoints.empty}
    {τ τ' : ℝ × BordismAmbient → ℝ × BordismAmbient}
    {P P' : SignedSubmanifold ℤˣ 1 (ℝ × BordismAmbient)}
    (hτ : IsSignedMap τ M.toSubmanifold P) (hτ' : IsSignedMap τ' M'.toSubmanifold P')
    {O O' : Set (ℝ × BordismAmbient)} (hO : IsOpen O) (hO' : IsOpen O')
    (hagree : AgreeOn O P M₁.toSubmanifold) (hagree' : AgreeOn O' P' M₁.toSubmanifold)
    (hmem : ∀ q ∈ M.toSubmanifold.carrier, τ q ∈ O)
    (hmem' : ∀ q ∈ M'.toSubmanifold.carrier, τ' q ∈ O')
    (hinj : Injective τ) (hinj' : Injective τ')
    (hdisj : ∀ p ∈ M.toSubmanifold.carrier, ∀ q ∈ M'.toSubmanifold.carrier, τ p ≠ τ' q)
    (hcover : M₁.toSubmanifold.carrier ⊆
      τ '' M.toSubmanifold.carrier ∪ τ' '' M'.toSubmanifold.carrier) :
    ∃ e : (M.closedManifold.disjointUnion M'.closedManifold).carrier ≃ₘ^∞⟮𝓡 1, 𝓡 1⟯
        M₁.closedManifold.carrier,
      IsOrientationPreserving (M.closedManifold.disjointUnion M'.closedManifold).orientation
        M₁.closedManifold.orientation e ∧
      (∀ x, M₁.toSubmanifold.incl (e (.inl x)) = τ (M.toSubmanifold.incl x)) ∧
      ∀ x, M₁.toSubmanifold.incl (e (.inr x)) = τ' (M'.toSubmanifold.incl x) := by
  obtain ⟨e, hl, hr⟩ := MooreBordism.exists_diffeomorph_parts hτ hτ' hO hO' hagree hagree' hmem
    hmem' hinj hinj' hdisj hcover
  refine ⟨e, ?_, hl, hr⟩
  have hls := fun x ↦ isLocalDiffeomorphAt_of_agreeOn hτ hO hagree (g := e ∘ Sum.inl)
    (fun p _ ↦ hl p) (hmem _ (M.toSubmanifold.incl_mem x))
  have hrs := fun x ↦ isLocalDiffeomorphAt_of_agreeOn hτ' hO' hagree' (g := e ∘ Sum.inr)
    (fun p _ ↦ hr p) (hmem' _ (M'.toSubmanifold.incl_mem x))
  have he : Sum.elim (⇑e ∘ Sum.inl) (⇑e ∘ Sum.inr) = ⇑e := funext fun z ↦ by cases z <;> rfl
  exact he ▸ IsOrientationPreserving.sumElim (fun x ↦ (hls x).2) (fun x ↦ (hrs x).2)
    (fun x ↦ (hls x).1.mdifferentiableAt (by simp))
    fun x ↦ (hrs x).1.mdifferentiableAt (by simp)

namespace TwoBordism

section

variable {ε : Type} [InvolutiveNeg ε]
  {M N M₁ N₁ : MooreBordism (BordismPoints.empty (ε := ε)) BordismPoints.empty} {a b : ℝ}

/-- A signed map into a straight 2-bordism which keeps heights and acts on the ends through maps
of the curves includes one slab into the other. -/
theorem IsStraight.exists_slabInclusion {S : TwoBordism M N} {U : TwoBordism M₁ N₁}
    (hS : S.IsStraight a b) (hU : U.IsStraight a b) {g : SurfaceAmbient → SurfaceAmbient}
    {S'' : SignedSubmanifold ε 2 SurfaceAmbient}
    (hf : IsSignedMap g S.toSubmanifold S'') {O : Set SurfaceAmbient} (hO : IsOpen O)
    (hagree : AgreeOn O S'' U.toSubmanifold) (hmem : ∀ q ∈ S.toSubmanifold.carrier, g q ∈ O)
    (hfst : ∀ q ∈ S.toSubmanifold.carrier, (g q).1 = q.1) (hinj : InjOn g S.toSubmanifold.carrier)
    {σ : M.toSubmanifold.Space → M₁.toSubmanifold.Space}
    {ρ : N.toSubmanifold.Space → N₁.toSubmanifold.Space}
    (hσ : ∀ x, ∀ s ∈ Ico a (a + 1 / 4),
      g (s, M.toSubmanifold.incl x) = (s, M₁.toSubmanifold.incl (σ x)))
    (hρ : ∀ y, ∀ s ∈ Ioc (b - 1 / 4) b,
      g (s, N.toSubmanifold.incl y) = (s, N₁.toSubmanifold.incl (ρ y)))
    (hσd : IsLocalDiffeomorph (𝓡 1) (𝓡 1) ∞ σ) (hρd : IsLocalDiffeomorph (𝓡 1) (𝓡 1) ∞ ρ) :
    ∃ φ : hS.slabPiece.Space → hU.slabPiece.Space,
      IsLocalDiffeomorph (collarModel 1) (collarModel 1) ∞ φ ∧ Injective φ ∧
      (∀ p, φ (hS.slabPiece.inIncl p) = hU.slabPiece.inIncl (Prod.map σ id p)) ∧
      (∀ p, φ (hS.slabPiece.outIncl p) = hU.slabPiece.outIncl (Prod.map ρ id p)) ∧
      ∀ q, U.surfaceVal (hU.slabPiece.val (φ q)) =
        g (S.surfaceVal (hS.slabPiece.val q)) := by
  have hmemS : ∀ z : S.Surface, S.surfaceVal z ∈ S.toSubmanifold.carrier := fun z ↦
    S.range_surfaceVal ▸ mem_range_self z
  have hmemU : ∀ z : S.Surface, g (S.surfaceVal z) ∈ U.toSubmanifold.carrier :=
    fun z ↦ (hagree _ (hmem _ (hmemS z))).1.1 (hf.1 (hmemS z))
  set G := S.surfaceTransfer U g
    fun z ↦ U.surfaceEquiv (U.toSubmanifold.point _ (hmemU z))
  have hval : ∀ z, U.surfaceVal (G z) = g (S.surfaceVal z) := fun z ↦
    surfaceVal_surfaceTransfer (hmemU z)
  have hloc := fun z ↦ isLocalDiffeomorphAt_of_surfaceVal (G := G) hf hO (fun w _ ↦ hval w)
    (z := z) (hmem _ (hmemS z))
  let φ : hS.slabPiece.Space → hU.slabPiece.Space := fun q ↦ ⟨G (hS.slabPiece.val q), by
    show (U.surfaceVal _).1 ∈ Icc a b
    rw [hval, hfst _ (hmemS _)]
    exact hS.slabPiece.val_mem q⟩
  have hφc : Continuous φ := Continuous.subtype_mk (continuous_iff_continuousAt.2 fun q ↦
    (hloc (hS.slabPiece.val q)).contMDiffAt.continuousAt.comp
      hS.slabPiece.continuous_val.continuousAt) _
  have hin : ∀ p, φ (hS.slabPiece.inIncl p) = hU.slabPiece.inIncl (Prod.map σ id p) := fun p ↦ by
    refine hU.slabPiece.val_injective (U.isEmbedding_surfaceVal.injective ((hval _).trans ?_))
    show g (S.surfaceVal (endCollar _ _ _ p)) = U.surfaceVal (endCollar _ _ _ _)
    rw [surfaceVal_climb hS, surfaceVal_climb hU]
    exact hσ p.1 _ (climb_mem a p.2)
  have hout : ∀ p, φ (hS.slabPiece.outIncl p) = hU.slabPiece.outIncl (Prod.map ρ id p) := fun p ↦ by
    refine hU.slabPiece.val_injective (U.isEmbedding_surfaceVal.injective ((hval _).trans ?_))
    show g (S.surfaceVal (endCollar _ _ _ p)) = U.surfaceVal (endCollar _ _ _ _)
    rw [surfaceVal_descend hS, surfaceVal_descend hU]
    exact hρ p.1 _ (descend_mem b p.2)
  have hl : IsLocalDiffeomorph (collarModel 1) (collarModel 1) ∞ φ := fun q ↦ by
    obtain ⟨(w | p) | p, rfl⟩ := hS.slabPiece.surjective_cover q
    · refine IsLocalDiffeomorphAt.of_comp (f := hU.slabPiece.val)
        (hU.slabPiece.isLocalDiffeomorphAt_val ?_) hφc.continuousAt
        ((hS.slabPiece.isLocalDiffeomorphAt_val (q := hS.slabPiece.innerIncl w) w.2).comp
          (K := collarModel 1) (P := U.Surface) (hloc w.1))
      refine hU.mem_inner_slabPiece ?_
      show (U.surfaceVal (G w.1)).1 ∈ Ioo a b
      rw [hval, hfst _ (hmemS _)]
      refine ⟨lt_of_le_of_ne w.2.1.1 fun he ↦ ?_, lt_of_le_of_ne w.2.1.2 fun he ↦ ?_⟩
      · obtain ⟨p, hp⟩ := (range_climbCollar hS).ge
          (show w.1 ∈ _ from ⟨w.2.1.1,
            by rw [show (S.surfaceVal w.1).1 = a from he.symm]; linarith⟩)
        refine w.2.2 (.inl ⟨p, (climb_eq_self_iff (a := a)).1 ?_, hp⟩)
        have he' : a = (S.surfaceVal w.1).1 := he
        rw [← hp, surfaceVal_climb hS] at he'
        exact he'.symm
      · obtain ⟨p, hp⟩ := (range_descendCollar hS).ge
          (show w.1 ∈ _ from ⟨by rw [show (S.surfaceVal w.1).1 = b from he]; linarith, w.2.1.2⟩)
        refine w.2.2 (.inr ⟨p, (descend_eq_self_iff (b := b)).1 ?_, hp⟩)
        have he' : (S.surfaceVal w.1).1 = b := he
        rw [← hp, surfaceVal_descend hS] at he'
        exact he'
    · refine (hS.slabPiece.isLocalDiffeomorph_inIncl p).of_comp_right ?_
      rw [show φ ∘ hS.slabPiece.inIncl = hU.slabPiece.inIncl ∘ Prod.map σ id from funext hin]
      exact ((hσd p.1).prodMap ((Diffeomorph.refl (𝓡∂ 1) _ ∞).isLocalDiffeomorph p.2)).comp _ _
        (hU.slabPiece.isLocalDiffeomorph_inIncl _)
    · refine (hS.slabPiece.isLocalDiffeomorph_outIncl p).of_comp_right ?_
      rw [show φ ∘ hS.slabPiece.outIncl = hU.slabPiece.outIncl ∘ Prod.map ρ id from funext hout]
      exact ((hρd p.1).prodMap ((Diffeomorph.refl (𝓡∂ 1) _ ∞).isLocalDiffeomorph p.2)).comp _ _
        (hU.slabPiece.isLocalDiffeomorph_outIncl _)
  refine ⟨φ, hl, fun q r h ↦ ?_, hin, hout, fun q ↦ hval _⟩
  have h' := (hval _).symm.trans ((congrArg (U.surfaceVal ∘ hU.slabPiece.val) h).trans (hval _))
  exact hS.slabPiece.val_injective
    (S.isEmbedding_surfaceVal.injective (hinj (hmemS _) (hmemS _) h'))

variable {M' N' : MooreBordism (BordismPoints.empty (ε := ε)) BordismPoints.empty}

/-- A straight slab covered disjointly, keeping heights, by two others is their sum. -/
theorem IsStraight.exists_diffeomorph_parts {S : TwoBordism M N} {T : TwoBordism M' N'}
    {U : TwoBordism M₁ N₁} (hS : S.IsStraight a b) (hT : T.IsStraight a b)
    (hU : U.IsStraight a b) {g g' : SurfaceAmbient → SurfaceAmbient}
    {S'' T'' : SignedSubmanifold ε 2 SurfaceAmbient}
    (hf : IsSignedMap g S.toSubmanifold S'') (hf' : IsSignedMap g' T.toSubmanifold T'')
    {O O' : Set SurfaceAmbient} (hO : IsOpen O) (hO' : IsOpen O')
    (hagree : AgreeOn O S'' U.toSubmanifold) (hagree' : AgreeOn O' T'' U.toSubmanifold)
    (hmem : ∀ q ∈ S.toSubmanifold.carrier, g q ∈ O)
    (hmem' : ∀ q ∈ T.toSubmanifold.carrier, g' q ∈ O')
    (hfst : ∀ q ∈ S.toSubmanifold.carrier, (g q).1 = q.1)
    (hfst' : ∀ q ∈ T.toSubmanifold.carrier, (g' q).1 = q.1)
    (hinj : InjOn g S.toSubmanifold.carrier) (hinj' : InjOn g' T.toSubmanifold.carrier)
    (hdisj : ∀ p ∈ S.toSubmanifold.carrier, ∀ q ∈ T.toSubmanifold.carrier, g p ≠ g' q)
    (hcover : U.toSubmanifold.carrier ⊆
      g '' S.toSubmanifold.carrier ∪ g' '' T.toSubmanifold.carrier)
    (e : (M.curve.disjointUnion M'.curve).carrier ≃ₘ^∞⟮𝓡 1, 𝓡 1⟯ M₁.curve.carrier)
    (hel : ∀ x, ∀ s ∈ Ico a (a + 1 / 4),
      g (s, M.toSubmanifold.incl x) = (s, M₁.toSubmanifold.incl (e (.inl x))))
    (her : ∀ x, ∀ s ∈ Ico a (a + 1 / 4),
      g' (s, M'.toSubmanifold.incl x) = (s, M₁.toSubmanifold.incl (e (.inr x))))
    (f : (N.curve.disjointUnion N'.curve).carrier ≃ₘ^∞⟮𝓡 1, 𝓡 1⟯ N₁.curve.carrier)
    (hfl : ∀ x, ∀ s ∈ Ioc (b - 1 / 4) b,
      g (s, N.toSubmanifold.incl x) = (s, N₁.toSubmanifold.incl (f (.inl x))))
    (hfr : ∀ x, ∀ s ∈ Ioc (b - 1 / 4) b,
      g' (s, N'.toSubmanifold.incl x) = (s, N₁.toSubmanifold.incl (f (.inr x)))) :
    ∃ Φ : (hS.slabPiece.Space ⊕ hT.slabPiece.Space) ≃ₘ^∞⟮collarModel 1, collarModel 1⟯
        hU.slabPiece.Space,
      (∀ q, U.surfaceVal (hU.slabPiece.val (Φ (.inl q))) =
        g (S.surfaceVal (hS.slabPiece.val q))) ∧
      (∀ q, U.surfaceVal (hU.slabPiece.val (Φ (.inr q))) =
        g' (T.surfaceVal (hT.slabPiece.val q))) ∧
      (∀ p, Φ (Manifold.sumProdMap hS.slabPiece.inIncl hT.slabPiece.inIncl p) =
        hU.slabPiece.inIncl (Prod.map e id p)) ∧
      ∀ p, Φ (Manifold.sumProdMap hS.slabPiece.outIncl hT.slabPiece.outIncl p) =
        hU.slabPiece.outIncl (Prod.map f id p) := by
  obtain ⟨φ, hφl, hφi, hφin, hφout, hφval⟩ := hS.exists_slabInclusion hU hf hO hagree hmem
    hfst hinj (σ := e ∘ Sum.inl) (ρ := f ∘ Sum.inl) hel hfl
    (fun x ↦ (isLocalDiffeomorph_inl x).comp (K := 𝓡 1) (P := M₁.curve.carrier)
      (e.isLocalDiffeomorph _))
    (fun x ↦ (isLocalDiffeomorph_inl x).comp (K := 𝓡 1) (P := N₁.curve.carrier)
      (f.isLocalDiffeomorph _))
  obtain ⟨ψ, hψl, hψi, hψin, hψout, hψval⟩ := hT.exists_slabInclusion hU hf' hO' hagree'
    hmem' hfst' hinj' (σ := e ∘ Sum.inr) (ρ := f ∘ Sum.inr) her hfr
    (fun x ↦ (isLocalDiffeomorph_inr x).comp (K := 𝓡 1) (P := M₁.curve.carrier)
      (e.isLocalDiffeomorph _))
    (fun x ↦ (isLocalDiffeomorph_inr x).comp (K := 𝓡 1) (P := N₁.curve.carrier)
      (f.isLocalDiffeomorph _))
  let Φ : hS.slabPiece.Space ⊕ hT.slabPiece.Space → hU.slabPiece.Space := Sum.elim φ ψ
  have hl : IsLocalDiffeomorph (collarModel 1) (collarModel 1) ∞ Φ
    | .inl q => (isLocalDiffeomorph_inl q).of_comp_right (hφl q)
    | .inr q => (isLocalDiffeomorph_inr q).of_comp_right (hψl q)
  have hne : ∀ q r, φ q ≠ ψ r := fun q r h ↦
    hdisj _ (S.range_surfaceVal ▸ mem_range_self (hS.slabPiece.val q))
      _ (T.range_surfaceVal ▸ mem_range_self (hT.slabPiece.val r))
      ((hφval q).symm.trans ((congrArg (U.surfaceVal ∘ hU.slabPiece.val) h).trans (hψval r)))
  have hb : Bijective Φ := by
    refine ⟨?_, fun z ↦ ?_⟩
    · rintro (q | q) (r | r) h
      · exact congrArg Sum.inl (hφi h)
      · exact absurd h (hne q r)
      · exact absurd h.symm (hne r q)
      · exact congrArg Sum.inr (hψi h)
    · have hh : (U.surfaceVal (hU.slabPiece.val z)).1 ∈ Icc a b := hU.slabPiece.val_mem z
      rcases hcover (U.range_surfaceVal ▸ mem_range_self (hU.slabPiece.val z)) with
        ⟨x, hx, hxz⟩ | ⟨x, hx, hxz⟩
      · obtain ⟨w, hw⟩ : x ∈ range S.surfaceVal := S.range_surfaceVal.symm ▸ hx
        have hwc : w ∈ hS.slabPiece.carrier := show (S.surfaceVal w).1 ∈ Icc a b by
          rw [hw, ← hfst x hx, hxz]; exact hh
        refine ⟨.inl ⟨w, hwc⟩, hU.slabPiece.val_injective
          (U.isEmbedding_surfaceVal.injective ((hφval _).trans ?_))⟩
        show g (S.surfaceVal w) = _
        rw [hw]
        exact hxz
      · obtain ⟨w, hw⟩ : x ∈ range T.surfaceVal := T.range_surfaceVal.symm ▸ hx
        have hwc : w ∈ hT.slabPiece.carrier := show (T.surfaceVal w).1 ∈ Icc a b by
          rw [hw, ← hfst' x hx, hxz]; exact hh
        refine ⟨.inr ⟨w, hwc⟩, hU.slabPiece.val_injective
          (U.isEmbedding_surfaceVal.injective ((hψval _).trans ?_))⟩
        show g' (T.surfaceVal w) = _
        rw [hw]
        exact hxz
  refine ⟨Manifold.diffeomorphOfBijectiveLocal Φ hl hb, hφval, hψval, ?_, ?_⟩
  · rintro ⟨x | x, t⟩
    · exact hφin (x, t)
    · exact hψin (x, t)
  · rintro ⟨y | y, t⟩
    · exact hφout (y, t)
    · exact hψout (y, t)

/-- The class without orientation of a straight slab covered disjointly, keeping heights, by two
others is the sum of their classes. -/
theorem IsStraight.unorientedSlabHom_parts {S : TwoBordism M N} {T : TwoBordism M' N'}
    {U : TwoBordism M₁ N₁} (hS : S.IsStraight a b) (hT : T.IsStraight a b)
    (hU : U.IsStraight a b) {g g' : SurfaceAmbient → SurfaceAmbient}
    {S'' T'' : SignedSubmanifold ε 2 SurfaceAmbient}
    (hf : IsSignedMap g S.toSubmanifold S'') (hf' : IsSignedMap g' T.toSubmanifold T'')
    {O O' : Set SurfaceAmbient} (hO : IsOpen O) (hO' : IsOpen O')
    (hagree : AgreeOn O S'' U.toSubmanifold) (hagree' : AgreeOn O' T'' U.toSubmanifold)
    (hmem : ∀ q ∈ S.toSubmanifold.carrier, g q ∈ O)
    (hmem' : ∀ q ∈ T.toSubmanifold.carrier, g' q ∈ O')
    (hfst : ∀ q ∈ S.toSubmanifold.carrier, (g q).1 = q.1)
    (hfst' : ∀ q ∈ T.toSubmanifold.carrier, (g' q).1 = q.1)
    (hinj : InjOn g S.toSubmanifold.carrier) (hinj' : InjOn g' T.toSubmanifold.carrier)
    (hdisj : ∀ p ∈ S.toSubmanifold.carrier, ∀ q ∈ T.toSubmanifold.carrier, g p ≠ g' q)
    (hcover : U.toSubmanifold.carrier ⊆
      g '' S.toSubmanifold.carrier ∪ g' '' T.toSubmanifold.carrier)
    (e : (M.curve.disjointUnion M'.curve).carrier ≃ₘ^∞⟮𝓡 1, 𝓡 1⟯ M₁.curve.carrier)
    (hel : ∀ x, ∀ s ∈ Ico a (a + 1 / 4),
      g (s, M.toSubmanifold.incl x) = (s, M₁.toSubmanifold.incl (e (.inl x))))
    (her : ∀ x, ∀ s ∈ Ico a (a + 1 / 4),
      g' (s, M'.toSubmanifold.incl x) = (s, M₁.toSubmanifold.incl (e (.inr x))))
    (f : (N.curve.disjointUnion N'.curve).carrier ≃ₘ^∞⟮𝓡 1, 𝓡 1⟯ N₁.curve.carrier)
    (hfl : ∀ x, ∀ s ∈ Ioc (b - 1 / 4) b,
      g (s, N.toSubmanifold.incl x) = (s, N₁.toSubmanifold.incl (f (.inl x))))
    (hfr : ∀ x, ∀ s ∈ Ioc (b - 1 / 4) b,
      g' (s, N'.toSubmanifold.incl x) = (s, N₁.toSubmanifold.incl (f (.inr x)))) :
    UnorientedBord.sumHom (unorientedSlabHom hS) (unorientedSlabHom hT) ≫
        (UnorientedBord.isoOfDiffeomorph (X := { manifold := N.curve.disjointUnion N'.curve })
          (Y := N₁.toUnorientedObj) f).hom =
      (UnorientedBord.isoOfDiffeomorph (X := { manifold := M.curve.disjointUnion M'.curve })
        (Y := M₁.toUnorientedObj) e).hom ≫ unorientedSlabHom hU := by
  obtain ⟨Φ, -, -, hin, hout⟩ := hS.exists_diffeomorph_parts hT hU hf hf' hO hO' hagree hagree' hmem
    hmem' hfst hfst' hinj hinj' hdisj hcover e hel her f hfl hfr
  refine (UnorientedBord.homMk_comp_ofDiffeomorph _ _).trans ((UnorientedBord.homMk_sound ?_).trans
    (UnorientedBord.ofDiffeomorph_comp_homMk _ _).symm)
  refine ⟨Φ, fun x ↦ .of_forall fun p ↦ hin p, fun y ↦ .of_forall ?_⟩
  rintro ⟨y, t⟩
  show Φ (Manifold.sumProdMap hS.slabPiece.outIncl hT.slabPiece.outIncl (f.symm y, t)) = _
  rw [hout, Prod.map_apply, Diffeomorph.apply_symm_apply]
  rfl

end

variable {M N M' N' M₁ N₁ : MooreBordism (BordismPoints.empty (ε := ℤˣ)) BordismPoints.empty}
  {a b : ℝ}

/-- A map of straight slabs which is read in the ambient space as a signed map preserves
orientation. -/
theorem IsStraight.isOrientationPreserving_of_slab {S : TwoBordism M N} {U : TwoBordism M₁ N₁}
    (hS : S.IsStraight a b) (hU : U.IsStraight a b) {f : SurfaceAmbient → SurfaceAmbient}
    {S'' : SignedSubmanifold ℤˣ 2 SurfaceAmbient} (hf : IsSignedMap f S.toSubmanifold S'')
    {O : Set SurfaceAmbient} (hO : IsOpen O) (hagree : AgreeOn O S'' U.toSubmanifold)
    (hmem : ∀ q ∈ S.toSubmanifold.carrier, f q ∈ O) {φ : hS.slab.Space → hU.slab.Space}
    (hl : IsLocalDiffeomorph (collarModel 1) (collarModel 1) ∞ φ)
    (hval : ∀ q, U.surfaceVal (hU.slab.val (φ q)) = f (S.surfaceVal (hS.slab.val q))) :
    IsOrientationPreserving hS.slab.orientation hU.slab.orientation φ := by
  have hmemS : ∀ z : S.Surface, S.surfaceVal z ∈ S.toSubmanifold.carrier := fun z ↦
    S.range_surfaceVal ▸ mem_range_self z
  have hmemU : ∀ z : S.Surface, f (S.surfaceVal z) ∈ U.toSubmanifold.carrier :=
    fun z ↦ (hagree _ (hmem _ (hmemS z))).1.1 (hf.1 (hmemS z))
  set G := S.surfaceTransfer U f fun z ↦ U.surfaceEquiv (U.toSubmanifold.point _ (hmemU z))
  have hG : ∀ z, U.surfaceVal (G z) = f (S.surfaceVal z) := fun z ↦
    surfaceVal_surfaceTransfer (hmemU z)
  have hcomp : ∀ q, hU.slab.val (φ q) = G (hS.slab.val q) := fun q ↦
    U.isEmbedding_surfaceVal.injective ((hval q).trans (hG _).symm)
  have hloc := fun z ↦ isLocalDiffeomorphAt_surfaceTransfer
    (hne := fun z ↦ U.surfaceEquiv (U.toSubmanifold.point _ (hmemU z))) hf hO hagree
    (z := z) (hmem _ (hmemS z))
  intro q
  exact PreservesOrientationAt.of_comp_left (g := hU.slab.val)
    (hU.slab.isOrientationPreserving_val _)
    (PreservesOrientationAt.congr (PreservesOrientationAt.comp (g := G) (hloc _).2
      (hS.slab.isOrientationPreserving_val q) ((hloc _).1.mdifferentiableAt (by simp))
      ((hS.slab.contMDiff_val _).mdifferentiableAt (by simp))) (.of_forall hcomp))
    ((hU.slab.contMDiff_val _).mdifferentiableAt (by simp)) ((hl q).mdifferentiableAt (by simp))

/-- The class of a straight slab covered disjointly, keeping heights, by two others is the sum of
their classes. -/
theorem IsStraight.slabHom_parts {S : TwoBordism M N} {T : TwoBordism M' N'}
    {U : TwoBordism M₁ N₁} (hS : S.IsStraight a b) (hT : T.IsStraight a b)
    (hU : U.IsStraight a b) {g g' : SurfaceAmbient → SurfaceAmbient}
    {S'' T'' : SignedSubmanifold ℤˣ 2 SurfaceAmbient}
    (hf : IsSignedMap g S.toSubmanifold S'') (hf' : IsSignedMap g' T.toSubmanifold T'')
    {O O' : Set SurfaceAmbient} (hO : IsOpen O) (hO' : IsOpen O')
    (hagree : AgreeOn O S'' U.toSubmanifold) (hagree' : AgreeOn O' T'' U.toSubmanifold)
    (hmem : ∀ q ∈ S.toSubmanifold.carrier, g q ∈ O)
    (hmem' : ∀ q ∈ T.toSubmanifold.carrier, g' q ∈ O')
    (hfst : ∀ q ∈ S.toSubmanifold.carrier, (g q).1 = q.1)
    (hfst' : ∀ q ∈ T.toSubmanifold.carrier, (g' q).1 = q.1)
    (hinj : InjOn g S.toSubmanifold.carrier) (hinj' : InjOn g' T.toSubmanifold.carrier)
    (hdisj : ∀ p ∈ S.toSubmanifold.carrier, ∀ q ∈ T.toSubmanifold.carrier, g p ≠ g' q)
    (hcover : U.toSubmanifold.carrier ⊆
      g '' S.toSubmanifold.carrier ∪ g' '' T.toSubmanifold.carrier)
    (e : (M.closedManifold.disjointUnion M'.closedManifold).carrier ≃ₘ^∞⟮𝓡 1, 𝓡 1⟯
      M₁.closedManifold.carrier)
    (heo : IsOrientationPreserving (M.closedManifold.disjointUnion M'.closedManifold).orientation
      M₁.closedManifold.orientation e)
    (hel : ∀ x, ∀ s ∈ Ico a (a + 1 / 4),
      g (s, M.toSubmanifold.incl x) = (s, M₁.toSubmanifold.incl (e (.inl x))))
    (her : ∀ x, ∀ s ∈ Ico a (a + 1 / 4),
      g' (s, M'.toSubmanifold.incl x) = (s, M₁.toSubmanifold.incl (e (.inr x))))
    (f : (N.closedManifold.disjointUnion N'.closedManifold).carrier ≃ₘ^∞⟮𝓡 1, 𝓡 1⟯
      N₁.closedManifold.carrier)
    (hfo : IsOrientationPreserving (N.closedManifold.disjointUnion N'.closedManifold).orientation
      N₁.closedManifold.orientation f)
    (hfl : ∀ x, ∀ s ∈ Ioc (b - 1 / 4) b,
      g (s, N.toSubmanifold.incl x) = (s, N₁.toSubmanifold.incl (f (.inl x))))
    (hfr : ∀ x, ∀ s ∈ Ioc (b - 1 / 4) b,
      g' (s, N'.toSubmanifold.incl x) = (s, N₁.toSubmanifold.incl (f (.inr x)))) :
    Bord.sumHom (slabHom hS) (slabHom hT) ≫
        (Bord.isoOfDiffeomorph
          (X := { manifold := N.closedManifold.disjointUnion N'.closedManifold })
          (Y := N₁.toObj) f hfo).hom =
      (Bord.isoOfDiffeomorph (X := { manifold := M.closedManifold.disjointUnion M'.closedManifold })
        (Y := M₁.toObj) e heo).hom ≫ slabHom hU := by
  obtain ⟨Φ, hl, hr, hin, hout⟩ := hS.exists_diffeomorph_parts hT hU hf hf' hO hO' hagree hagree'
    hmem hmem' hfst hfst' hinj hinj' hdisj hcover e hel her f hfl hfr
  have hφl : IsLocalDiffeomorph (collarModel 1) (collarModel 1) ∞
      (Φ ∘ (Sum.inl : hS.slabPiece.Space → hS.slabPiece.Space ⊕ hT.slabPiece.Space)) := fun q ↦
    (isLocalDiffeomorph_inl q).comp _ _ (Φ.isLocalDiffeomorph _)
  have hψl : IsLocalDiffeomorph (collarModel 1) (collarModel 1) ∞
      (Φ ∘ (Sum.inr : hT.slabPiece.Space → hS.slabPiece.Space ⊕ hT.slabPiece.Space)) := fun q ↦
    (isLocalDiffeomorph_inr q).comp _ _ (Φ.isLocalDiffeomorph _)
  refine (Bord.homMk_comp_ofDiffeomorph _ _ _).trans ((Bord.homMk_sound ?_).trans
    (Bord.ofDiffeomorph_comp_homMk _ _ _).symm)
  have hsum := IsOrientationPreserving.sumElim
    (hS.isOrientationPreserving_of_slab hU hf hO hagree hmem hφl hl)
    (hT.isOrientationPreserving_of_slab hU hf' hO' hagree' hmem' hψl hr)
    (hφl.mdifferentiable (by simp)) (hψl.mdifferentiable (by simp))
  have he : Sum.elim (⇑Φ ∘ Sum.inl) (⇑Φ ∘ Sum.inr) = ⇑Φ := funext fun z ↦ by cases z <;> rfl
  refine ⟨Φ, he ▸ hsum, fun x ↦ .of_forall fun p ↦ hin p, fun y ↦ .of_forall ?_⟩
  rintro ⟨y, t⟩
  show Φ (Manifold.sumProdMap hS.slabPiece.outIncl hT.slabPiece.outIncl (f.symm y, t)) = _
  rw [hout, Prod.map_apply, Diffeomorph.apply_symm_apply]
  rfl

end TwoBordism

end Canon
