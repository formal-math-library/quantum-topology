import Canon.Other.Proofs.Lemmas.Manifold.ConnectedComponents
import Canon.Other.Proofs.TQFT.FiniteGauge.BoundaryField
import Mathlib.Topology.LocallyConstant.Basic

/-!
# Counting colourings of bordisms

A colouring of a space by `n` colours is a locally constant map to `Fin n`. The number of
colourings of a bordism with given colours on both ends is invariant under equivalence,
multiplicative under disjoint union and behaves like a matrix product under gluing.
-/

open scoped Manifold ContDiff Topology
open Set Function Canon.Manifold

noncomputable section

namespace Canon.Colouring

open FiniteGauge (inInclusion outInclusion)

variable {d n : ℕ}

/-- A locally connected space with finitely many components has finitely many colourings. -/
theorem finite (M : Type*) [TopologicalSpace M] [CompactSpace M] [LocallyConnectedSpace M] :
    Finite (LocallyConstant M (Fin n)) := by
  have := finite_connectedComponents M
  refine Finite.of_injective
    (fun c : LocallyConstant M (Fin n) ↦ fun q : ConnectedComponents M ↦
      c (surjInv ConnectedComponents.surjective_coe q)) fun c c' h ↦ ?_
  ext x
  have hx : ∀ c : LocallyConstant M (Fin n),
      c (surjInv ConnectedComponents.surjective_coe (x : ConnectedComponents M)) = c x := fun c ↦
    c.isLocallyConstant.apply_eq_of_isPreconnected isPreconnected_connectedComponent
      (ConnectedComponents.coe_eq_coe'.1
        (surjInv_eq ConnectedComponents.surjective_coe (x : ConnectedComponents M)))
      mem_connectedComponent
  exact congrArg Fin.val ((hx c).symm.trans ((congrFun h _).trans (hx c')))

instance : LocallyConnectedSpace (EuclideanHalfSpace 1) :=
  have : LocallyPathConnectedSpace {x : EuclideanSpace ℝ (Fin 1) | 0 ≤ x 0} :=
    (convex_halfSpace_ge (EuclideanSpace.proj (𝕜 := ℝ) (0 : Fin 1)).toLinearMap.isLinear
      0).locallyPathConnectedSpace
  inferInstanceAs (LocallyConnectedSpace {x : EuclideanSpace ℝ (Fin 1) | 0 ≤ x 0})

instance (X : ClosedOrientedManifold d) : Finite (LocallyConstant X.carrier (Fin n)) :=
  have := ChartedSpace.locallyConnectedSpace (EuclideanSpace ℝ (Fin d)) X.carrier
  finite X.carrier

instance {X Y : ClosedOrientedManifold d} (W : Bordism X Y) :
    Finite (LocallyConstant W.carrier (Fin n)) :=
  have : LocallyConnectedSpace
      (ModelProd (EuclideanSpace ℝ (Fin d)) (EuclideanHalfSpace 1)) :=
    inferInstanceAs (LocallyConnectedSpace (EuclideanSpace ℝ (Fin d) × EuclideanHalfSpace 1))
  have := ChartedSpace.locallyConnectedSpace
    (ModelProd (EuclideanSpace ℝ (Fin d)) (EuclideanHalfSpace 1)) W.carrier
  finite W.carrier

variable {X Y Z X' Y' : ClosedOrientedManifold d}

/-- The colourings of a bordism with given colours on both ends. -/
abbrev Extension (W : Bordism X Y) (a : LocallyConstant X.carrier (Fin n))
    (b : LocallyConstant Y.carrier (Fin n)) : Type :=
  {c : LocallyConstant W.carrier (Fin n) //
    c.comap (inInclusion W) = a ∧ c.comap (outInclusion W) = b}

/-- The number of colourings of a bordism with given colours on both ends. -/
def count (W : Bordism X Y) (a : LocallyConstant X.carrier (Fin n))
    (b : LocallyConstant Y.carrier (Fin n)) : ℕ :=
  Nat.card (Extension W a b)

theorem count_congr {W W' : Bordism X Y} (h : W.IsEquivalent W')
    (a : LocallyConstant X.carrier (Fin n)) (b : LocallyConstant Y.carrier (Fin n)) :
    count W a b = count W' a b := by
  obtain ⟨Φ, -, hi, ho⟩ := h
  refine Nat.card_congr (Equiv.subtypeEquiv (LocallyConstant.congrLeft Φ.toHomeomorph) fun c ↦ ?_)
  have h₁ : ∀ x, Φ.symm (W'.inCollar (x, 0)) = W.inCollar (x, 0) := fun x ↦
    Φ.symm_apply_eq.2 (hi x).eq_of_nhds.symm
  have h₂ : ∀ y, Φ.symm (W'.outCollar (y, 0)) = W.outCollar (y, 0) := fun y ↦
    Φ.symm_apply_eq.2 (ho y).eq_of_nhds.symm
  refine and_congr (Eq.congr ?_ rfl) (Eq.congr ?_ rfl) <;> refine LocallyConstant.ext fun x ↦ ?_
  exacts [congrArg c (h₁ x).symm, congrArg c (h₂ x).symm]

/-! ### Cylinders -/

/-- Colourings of a cylinder are those of its bottom. -/
def cylinderEquiv (M : Type*) [TopologicalSpace M] :
    LocallyConstant (M × Icc (0 : ℝ) 1) (Fin n) ≃ LocallyConstant M (Fin n) where
  toFun c := c.comap ((ContinuousMap.id M).prodMk
    (ContinuousMap.const M (⟨0, left_mem_Icc.2 zero_le_one⟩ : Icc (0 : ℝ) 1)))
  invFun a := a.comap ⟨Prod.fst, continuous_fst⟩
  left_inv c := by
    ext ⟨x, t⟩
    exact congrArg Fin.val (c.isLocallyConstant.apply_eq_of_isPreconnected
      (isPreconnected_range (f := fun t : Icc (0 : ℝ) 1 ↦ (x, t)) (by fun_prop))
      ⟨_, rfl⟩ ⟨t, rfl⟩)
  right_inv a := rfl

theorem count_cylinder (φ : X.carrier ≃ₘ^∞⟮𝓡 d, 𝓡 d⟯ Y.carrier)
    (hφ : IsOrientationPreserving X.orientation Y.orientation φ)
    (a : LocallyConstant X.carrier (Fin n)) (b : LocallyConstant Y.carrier (Fin n))
    [Decidable (b.comap ⟨φ, φ.continuous⟩ = a)] :
    count (Bordism.cylinder φ hφ) a b =
      if b.comap ⟨φ, φ.continuous⟩ = a then 1 else 0 := by
  have h₀ : ∀ c : LocallyConstant (Bordism.cylinder φ hφ).carrier (Fin n),
      c.comap (inInclusion (Bordism.cylinder φ hφ)) = cylinderEquiv X.carrier c := fun c ↦
    LocallyConstant.ext fun x ↦ congrArg c (cylinderCollarBot_zero x)
  have h₁ : ∀ c : LocallyConstant (Bordism.cylinder φ hφ).carrier (Fin n),
      (c.comap (outInclusion (Bordism.cylinder φ hφ))).comap ⟨φ, φ.continuous⟩ =
        cylinderEquiv X.carrier c := fun c ↦ by
    refine LocallyConstant.ext fun x ↦ ?_
    refine Eq.trans (congrArg c (?_ : _ = ((x, ⟨1, by norm_num⟩) : X.carrier × Icc (0 : ℝ) 1)))
      (congrArg (fun e : LocallyConstant _ (Fin n) ↦ e (x, ⟨1, by norm_num⟩))
        ((cylinderEquiv X.carrier).symm_apply_apply c)).symm
    show cylinderCollarTop X.carrier (φ.symm (φ x), 0) = _
    rw [φ.symm_apply_apply, cylinderCollarTop_zero]
  split_ifs with h
  · refine Nat.card_eq_one_iff_unique.2 ⟨⟨fun c c' ↦ Subtype.ext
      ((cylinderEquiv X.carrier).injective ?_)⟩,
        ⟨⟨(cylinderEquiv X.carrier).symm a, ?_, ?_⟩⟩⟩
    · exact ((h₀ _).symm.trans c.2.1).trans (c'.2.1.symm.trans (h₀ _))
    · exact (h₀ _).trans ((cylinderEquiv X.carrier).apply_symm_apply a)
    · refine LocallyConstant.comap_injective ⟨φ, φ.continuous⟩ φ.surjective ?_
      exact (h₁ _).trans (((cylinderEquiv X.carrier).apply_symm_apply a).trans h.symm)
  · refine Nat.card_eq_zero.2 (Or.inl ⟨fun c ↦ h ?_⟩)
    rw [← c.2.2, h₁, ← h₀, c.2.1]

/-! ### Gluing -/

theorem count_comp [Fintype (LocallyConstant Y.carrier (Fin n))] (W : Bordism X Y)
    (V : Bordism Y Z) (a : LocallyConstant X.carrier (Fin n))
    (c : LocallyConstant Z.carrier (Fin n)) :
    count (W.comp V) a c = ∑ b, count W a b * count V b c := by
  let G := W.gluing V
  let l : C(W.carrier, (W.comp V).carrier) := ⟨G.inl, G.continuous_inl⟩
  let r : C(V.carrier, (W.comp V).carrier) := ⟨G.inr, G.continuous_inr⟩
  have hseam : ∀ y, l (outInclusion W y) = r (inInclusion V y) := fun y ↦
    G.inl_eq_inr_iff.2 ⟨y, rfl, rfl⟩
  let F : Extension (W.comp V) a c → Σ b, Extension W a b × Extension V b c := fun e ↦
    ⟨(e.1.comap l).comap (outInclusion W), ⟨e.1.comap l, e.2.1, rfl⟩,
      ⟨e.1.comap r, LocallyConstant.ext fun y ↦ congrArg e.1 (hseam y).symm, e.2.2⟩⟩
  have hF : Bijective F := by
    refine ⟨fun e e' h ↦ Subtype.ext (LocallyConstant.ext fun p ↦ ?_), fun ⟨b, u, v⟩ ↦ ?_⟩
    · have hl := congrArg (fun s ↦ s.2.1.1) h
      have hr := congrArg (fun s ↦ s.2.2.1) h
      rcases G.exists_inl_or_inr p with ⟨w, rfl⟩ | ⟨w, rfl⟩
      exacts [LocallyConstant.congr_fun hl w, LocallyConstant.congr_fun hr w]
    have huv : ∀ w w', G.inl w = G.inr w' → u.1 w = v.1 w' := fun w w' h ↦ by
      obtain ⟨y, rfl, rfl⟩ := G.inl_eq_inr_iff.1 h
      exact (LocallyConstant.congr_fun u.2.2 y).trans (LocallyConstant.congr_fun v.2.1 y).symm
    classical
    let g : G.Space → Fin n := fun p ↦
      if h : ∃ w, G.inl w = p then u.1 h.choose
      else v.1 ((G.exists_inl_or_inr p).resolve_left h).choose
    have gl : ∀ w, g (G.inl w) = u.1 w := fun w ↦ by
      have h : ∃ w', G.inl w' = G.inl w := ⟨w, rfl⟩
      exact (dif_pos h).trans (congrArg u.1 (G.inl_injective h.choose_spec))
    have gr : ∀ w, g (G.inr w) = v.1 w := fun w ↦ by
      by_cases h : ∃ w', G.inl w' = G.inr w
      · exact (dif_pos h).trans (huv _ _ h.choose_spec)
      · refine (dif_neg h).trans (congrArg v.1 (G.inr_injective ?_))
        exact ((G.exists_inl_or_inr (G.inr w)).resolve_left h).choose_spec
    have hg : IsLocallyConstant g := by
      rw [IsLocallyConstant.iff_continuous, continuous_iff_isClosed]
      intro s _
      have : g ⁻¹' s = G.inl '' (u.1 ⁻¹' s) ∪ G.inr '' (v.1 ⁻¹' s) := by
        ext p
        rcases G.exists_inl_or_inr p with ⟨w, rfl⟩ | ⟨w, rfl⟩
        · simp only [mem_preimage, gl, mem_union, G.inl_injective.mem_set_image]
          refine ⟨Or.inl, fun h ↦ h.elim id fun ⟨w', hw', h⟩ ↦ ?_⟩
          rwa [huv w w' h.symm]
        · simp only [mem_preimage, gr, mem_union, G.inr_injective.mem_set_image]
          refine ⟨Or.inr, fun h ↦ h.elim (fun ⟨w', hw', h⟩ ↦ ?_) id⟩
          rwa [← huv w' w h]
      rw [this]
      have : T2Space G.Space := inferInstanceAs (T2Space (W.comp V).carrier)
      exact ((((isClosed_discrete s).preimage u.1.continuous).isCompact.image
        G.continuous_inl).isClosed).union
          ((((isClosed_discrete s).preimage v.1.continuous).isCompact.image
            G.continuous_inr).isClosed)
    refine ⟨⟨⟨g, hg⟩, LocallyConstant.ext fun x ↦ ?_, LocallyConstant.ext fun z ↦ ?_⟩, ?_⟩
    · exact (gl _).trans (LocallyConstant.congr_fun u.2.1 x)
    · exact (gr _).trans (LocallyConstant.congr_fun v.2.2 z)
    · have hb : (((⟨g, hg⟩ : LocallyConstant _ (Fin n)).comap l).comap (outInclusion W)) = b :=
        LocallyConstant.ext fun y ↦ (gl _).trans (LocallyConstant.congr_fun u.2.2 y)
      have key : ∀ s t : Σ b, Extension W a b × Extension V b c,
          s.1 = t.1 → s.2.1.1 = t.2.1.1 → s.2.2.1 = t.2.2.1 → s = t := by
        rintro ⟨b₁, ⟨u₁, hu₁⟩, ⟨v₁, hv₁⟩⟩ ⟨b₂, ⟨u₂, hu₂⟩, ⟨v₂, hv₂⟩⟩ rfl rfl rfl
        rfl
      exact key _ _ hb (LocallyConstant.ext gl) (LocallyConstant.ext gr)
  simp only [count, Nat.card_congr (Equiv.ofBijective F hF), Nat.card_sigma, Nat.card_prod]

/-! ### Disjoint unions -/

/-- Colourings of a disjoint union are pairs of colourings. -/
def sumEquiv (M N : Type*) [TopologicalSpace M] [TopologicalSpace N] :
    LocallyConstant (M ⊕ N) (Fin n) ≃ LocallyConstant M (Fin n) × LocallyConstant N (Fin n) where
  toFun c := (c.comap ⟨Sum.inl, continuous_inl⟩, c.comap ⟨Sum.inr, continuous_inr⟩)
  invFun p := ⟨Sum.elim p.1 p.2, (IsLocallyConstant.iff_continuous _).2
    (p.1.continuous.sumElim p.2.continuous)⟩
  left_inv c := by ext (x | x) <;> rfl
  right_inv p := rfl

theorem count_sum (W : Bordism X Y) (V : Bordism X' Y')
    (a : LocallyConstant (X.disjointUnion X').carrier (Fin n))
    (b : LocallyConstant (Y.disjointUnion Y').carrier (Fin n)) :
    count (W.sum V) a b =
      count W (sumEquiv X.carrier X'.carrier a).1 (sumEquiv Y.carrier Y'.carrier b).1 *
        count V (sumEquiv X.carrier X'.carrier a).2 (sumEquiv Y.carrier Y'.carrier b).2 := by
  rw [count, count, count, ← Nat.card_prod]
  refine Nat.card_congr ((Equiv.subtypeEquiv (sumEquiv W.carrier V.carrier)
    (q := fun p ↦ (p.1.comap (inInclusion W) = (sumEquiv X.carrier X'.carrier a).1 ∧
        p.1.comap (outInclusion W) = (sumEquiv Y.carrier Y'.carrier b).1) ∧
      p.2.comap (inInclusion V) = (sumEquiv X.carrier X'.carrier a).2 ∧
        p.2.comap (outInclusion V) = (sumEquiv Y.carrier Y'.carrier b).2) fun c ↦ ?_).trans
    ⟨fun c ↦ (⟨c.1.1, c.2.1⟩, ⟨c.1.2, c.2.2⟩), fun q ↦ ⟨(q.1.1, q.2.1), q.1.2, q.2.2⟩,
      fun _ ↦ rfl, fun _ ↦ rfl⟩)
  constructor
  · rintro ⟨rfl, rfl⟩
    exact ⟨⟨rfl, rfl⟩, rfl, rfl⟩
  · rintro ⟨⟨h₁, h₂⟩, h₃, h₄⟩
    refine ⟨LocallyConstant.ext fun x ↦ ?_, LocallyConstant.ext fun y ↦ ?_⟩
    · rcases x with x | x
      exacts [LocallyConstant.congr_fun h₁ x, LocallyConstant.congr_fun h₃ x]
    · rcases y with y | y
      exacts [LocallyConstant.congr_fun h₂ y, LocallyConstant.congr_fun h₄ y]

/-! ### Connected bordisms -/

/-- A colouring of a connected bordism is one colour, which both ends carry. -/
theorem count_of_connected (W : Bordism X Y) [ConnectedSpace W.carrier]
    (a : LocallyConstant X.carrier (Fin n)) (b : LocallyConstant Y.carrier (Fin n)) :
    count W a b = Nat.card {i : Fin n // a = .const X.carrier i ∧ b = .const Y.carrier i} := by
  have w : W.carrier := Classical.arbitrary _
  refine Nat.card_congr ⟨fun c ↦ ⟨c.1 w, ?_, ?_⟩, fun i ↦ ⟨.const W.carrier i.1,
    i.2.1.symm, i.2.2.symm⟩, fun c ↦ Subtype.ext (LocallyConstant.eq_const c.1 w).symm,
    fun i ↦ rfl⟩
  · exact c.2.1.symm.trans (congrArg (LocallyConstant.comap (inInclusion W))
      (LocallyConstant.eq_const c.1 w))
  · exact c.2.2.symm.trans (congrArg (LocallyConstant.comap (outInclusion W))
      (LocallyConstant.eq_const c.1 w))

end Canon.Colouring

end
