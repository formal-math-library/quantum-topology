/-
Tests for connected sums along several balls.
-/
import Canon.Lemmas.Manifold.BallChart
import Canon.Lemmas.Manifold.LocalDiffeomorphAt
import Canon.Lemmas.Manifold.LocalDiffeomorphSum
import Canon.Lemmas.Manifold.Orientation.Diffeomorph
import Canon.Lemmas.Manifold.Orientation.Inversion
import Canon.Lemmas.Manifold.Orientation.Sum
import Canon.Lemmas.Manifold.SphereBall
import Canon.Knot.Tube
import Canon.Lemmas.Manifold3.ConnectedSum.MapsInto
import Canon.Manifold.Orientation.Sum
import Canon.Published3.Manifold.MultipleConnectedSum

/-!
# Tests for connected sums along several balls

* With one ball in each manifold these are the connected sums `Manifold3.IsConnectedSum`, and without
  balls the disjoint union.
* In dimension zero, where a ball is a point, the points are counted.
* The two manifolds may be exchanged, and two spheres joined to a manifold along one ball in each do
  not change it.
* A framed link of a 3-manifold away from the balls is carried over.
-/

namespace Published3.MultipleConnectedSumSanity

open Manifold Metric Module Set
open scoped Manifold ContDiff

variable {E : Type*} [NormedAddCommGroup E] [InnerProductSpace ℝ E] {H : Type*} [TopologicalSpace H]
  {I : ModelWithCorners ℝ E H} {M : Type*} [TopologicalSpace M] [ChartedSpace H M] [IsManifold I ∞ M]
  {N : Type*} [TopologicalSpace N] [ChartedSpace H N] [IsManifold I ∞ N] {P : Type*}
  [TopologicalSpace P] [ChartedSpace H P] [IsManifold I ∞ P] {oM : Manifold.Orientation I M}
  {oN : Manifold.Orientation I N} {oP : Manifold.Orientation I P}

/-- The inversion maps the punctured space to itself. -/
theorem inversion_ne_zero {x : E} (hx : x ≠ 0) : EuclideanGeometry.inversion (0 : E) 1 x ≠ 0 := by
  simpa [EuclideanGeometry.inversion_eq_center'] using hx

omit [InnerProductSpace ℝ E] in
/-- One ball has one centre. -/
theorem range_center {X : Type*} (a : Fin 1 → E → X) : (range fun k => a k 0) = {a 0 0} :=
  range_unique

/-- With one ball in each manifold these are the connected sums that are not empty. -/
theorem isConnectedSum_iff [Nonempty P] : Manifold3.IsConnectedSum oM oN oP ↔
    ∃ (a : Fin 1 → E → M) (b : Fin 1 → E → N) (f : M → P) (g : N → P),
      IsMultipleConnectedSum oM oN oP a b f g := by
  constructor
  · intro h
    obtain ⟨i₁, i₂, j₁, j₂, h1, h2, h3, h4, h5, h6, h7, h8, h9, h10, h11, h12, h13, h14⟩ :=
      h.exists_mapsInto
    refine ⟨fun _ => i₁, fun _ => i₂, j₁, j₂, fun _ => h1,
      fun p q h => Prod.ext (Subsingleton.elim _ _) (h2 h), fun _ => h3,
      fun p q h => Prod.ext (Subsingleton.elim _ _) (h4 h), fun _ => h5, ?_, ?_, ?_, ?_, ?_, ?_, ?_,
      ?_⟩ <;> simp only [range_const]
    exacts [h6, h7, h10, h8, h9, h11, h12, fun x hx y hy => ⟨fun h => by
      obtain ⟨_, ⟨z, hz, rfl⟩, hzx⟩ := h13.subset ⟨⟨x, hx, rfl⟩, ⟨y, hy, h.symm⟩⟩
      exact ⟨0, z, hz, h7 (fun h0 => hz (h2 h0)) hx hzx,
        h9 (fun h0 => inversion_ne_zero hz (h4 h0)) hy ((h14 z hz).symm.trans (hzx.trans h))⟩,
      fun ⟨_, z, hz, hx, hy⟩ => hx ▸ hy ▸ h14 z hz⟩]
  · rintro ⟨a, b, f, g, h⟩
    have ha : ∀ z ≠ 0, a 0 z ∉ range fun k => a k 0 := fun z hz ⟨k, hk⟩ =>
      hz (congrArg Prod.snd (h.left_injective (a₁ := (k, 0)) (a₂ := (0, z)) hk)).symm
    have hb : ∀ z ≠ 0, b 0 z ∉ range fun k => b k 0 := fun z hz ⟨k, hk⟩ =>
      hz (congrArg Prod.snd (h.right_injective (a₁ := (k, 0)) (a₂ := (0, z)) hk)).symm
    have hglue : ∀ z ≠ 0, f (a 0 z) = g (b 0 (EuclideanGeometry.inversion 0 1 z)) := fun z hz =>
      (h.apply_eq_iff _ (ha z hz) _ (hb _ (inversion_ne_zero hz))).2 ⟨0, z, hz, rfl, rfl⟩
    have h1 := h.left
    have h2 := h.left_injOn
    have h3 := h.right
    have h4 := h.right_injOn
    have h5 := h.union_eq_univ
    rw [range_center a] at h1 h2 h5
    rw [range_center b] at h3 h4 h5
    refine Manifold3.isConnectedSum_of_mapsInto (h.left_ball 0) (fun x y hxy =>
      congrArg Prod.snd (h.left_injective (a₁ := (0, x)) (a₂ := (0, y)) hxy)) (h.right_ball 0)
      (fun x y hxy => congrArg Prod.snd (h.right_injective (a₁ := (0, x)) (a₂ := (0, y)) hxy))
      (h.orientation 0) h1 h2 h3 h4 (fun x hx => h.left_preservesAt x (by rwa [range_center]))
      (fun y hy => h.right_preservesAt y (by rwa [range_center])) h5 ?_ hglue
    rw [← range_center a, ← range_center b]
    refine Subset.antisymm ?_ ?_
    · rintro _ ⟨⟨x, hx, rfl⟩, y, hy, hxy⟩
      obtain ⟨k, z, hz, rfl, -⟩ := (h.apply_eq_iff x hx y hy).1 hxy.symm
      obtain rfl : k = 0 := Subsingleton.elim _ _
      exact ⟨_, ⟨z, hz, rfl⟩, rfl⟩
    · rintro _ ⟨_, ⟨z, hz, rfl⟩, rfl⟩
      exact ⟨⟨_, ha z hz, rfl⟩, ⟨_, hb _ (inversion_ne_zero hz), (hglue z hz).symm⟩⟩

/-- Without balls the result is the disjoint union. -/
theorem isMultipleConnectedSum_zero (a : Fin 0 → E → M) (b : Fin 0 → E → N) :
    IsMultipleConnectedSum oM oN (oM.sum oN) a b Sum.inl Sum.inr where
  left_ball k := k.elim0
  left_injective p := p.1.elim0
  right_ball k := k.elim0
  right_injective p := p.1.elim0
  orientation k := k.elim0
  left x := isLocalDiffeomorphAt_inl x.1
  left_injOn := Sum.inl_injective.injOn
  left_preservesAt x _ := Orientation.preserves_inl oM oN x
  right y := isLocalDiffeomorphAt_inr y.1
  right_injOn := Sum.inr_injective.injOn
  right_preservesAt y _ := Orientation.preserves_inr oM oN y
  union_eq_univ := by simp
  apply_eq_iff x _ y _ := by simp

variable {m : ℕ} {a : Fin m → E → M} {b : Fin m → E → N} {f : M → P} {g : N → P}

/-- In dimension zero, one point is removed from each manifold for every ball. -/
theorem card_add_two_mul [Subsingleton E] [Finite M] [Finite N]
    (h : IsMultipleConnectedSum oM oN oP a b f g) :
    Nat.card P + 2 * m = Nat.card M + Nat.card N := by
  have ha : (range fun k => a k 0).ncard = m := by
    rw [← Set.image_univ, Set.ncard_image_of_injective _ fun k l hkl =>
      congrArg Prod.fst (h.left_injective (a₁ := (k, 0)) (a₂ := (l, 0)) hkl), Set.ncard_univ,
      Nat.card_eq_fintype_card, Fintype.card_fin]
  have hb : (range fun k => b k 0).ncard = m := by
    rw [← Set.image_univ, Set.ncard_image_of_injective _ fun k l hkl =>
      congrArg Prod.fst (h.right_injective (a₁ := (k, 0)) (a₂ := (l, 0)) hkl), Set.ncard_univ,
      Nat.card_eq_fintype_card, Fintype.card_fin]
  have hd : Disjoint (f '' (range fun k => a k 0)ᶜ) (g '' (range fun k => b k 0)ᶜ) := by
    refine Set.disjoint_left.2 ?_
    rintro _ ⟨x, hx, rfl⟩ ⟨y, hy, hxy⟩
    obtain ⟨k, z, hz, -⟩ := (h.apply_eq_iff x hx y hy).1 hxy.symm
    exact hz (Subsingleton.elim z 0)
  have hP : Nat.card P = (range fun k => a k 0)ᶜ.ncard + (range fun k => b k 0)ᶜ.ncard := by
    rw [← Set.ncard_univ, ← h.union_eq_univ, Set.ncard_union_eq hd,
      h.left_injOn.ncard_image, h.right_injOn.ncard_image]
  have h1 := Set.ncard_add_ncard_compl (range fun k => a k 0)
  have h2 := Set.ncard_add_ncard_compl (range fun k => b k 0)
  omega

/-- The two manifolds may be exchanged. -/
theorem symm (h : IsMultipleConnectedSum oM oN oP a b f g) :
    IsMultipleConnectedSum oN oM oP b a g f where
  left_ball := h.right_ball
  left_injective := h.right_injective
  right_ball := h.left_ball
  right_injective := h.left_injective
  orientation k := by
    obtain ⟨o, hp, hr⟩ := h.orientation k
    refine ⟨-o, fun y => ?_, fun x => ?_⟩
    · have := (hr y).neg
      rwa [Manifold.Orientation.neg_neg, Orientation.neg_ofModel] at this
    · have := (hp x).neg
      rwa [Orientation.neg_ofModel] at this
  left := h.right
  left_injOn := h.right_injOn
  left_preservesAt := h.right_preservesAt
  right := h.left
  right_injOn := h.left_injOn
  right_preservesAt := h.left_preservesAt
  union_eq_univ := (Set.union_comm _ _).trans h.union_eq_univ
  apply_eq_iff y hy x hx := by
    refine eq_comm.trans ((h.apply_eq_iff x hx y hy).trans ⟨?_, ?_⟩)
    · rintro ⟨k, z, hz, rfl, rfl⟩
      exact ⟨k, _, inversion_ne_zero hz, rfl,
        by rw [EuclideanGeometry.inversion_inversion _ one_ne_zero]⟩
    · rintro ⟨k, z, hz, rfl, rfl⟩
      exact ⟨k, _, inversion_ne_zero hz, rfl,
        by rw [EuclideanGeometry.inversion_inversion _ one_ne_zero]⟩

/-- Let the second manifold without the centres of its balls be covered by the disjoint charts `κ k`,
which are matched with the balls by the inversion.  Then the first manifold is the result: the charts
fill its balls. -/
theorem self_of_charts [NeZero m] [Nontrivial E] [FiniteDimensional ℝ E] {κ : Fin m → E → N}
    (h1 : ∀ k, IsLocalDiffeomorph 𝓘(ℝ, E) I ∞ (a k))
    (h2 : Function.Injective fun p : Fin m × E => a p.1 p.2)
    (h3 : ∀ k, IsLocalDiffeomorph 𝓘(ℝ, E) I ∞ (b k))
    (h4 : Function.Injective fun p : Fin m × E => b p.1 p.2)
    (hκ : ∀ k, IsLocalDiffeomorph 𝓘(ℝ, E) I ∞ (κ k))
    (hκ' : Function.Injective fun p : Fin m × E => κ p.1 p.2)
    (hr : (range fun p : Fin m × E => κ p.1 p.2) = (range fun k => b k 0)ᶜ)
    (hg : ∀ k, ∀ y ≠ 0, b k y = κ k (EuclideanGeometry.inversion 0 1 y))
    (ho : ∀ k, ∃ o : _root_.Orientation ℝ E (Fin (finrank ℝ E)),
      (Orientation.ofModel 𝓘(ℝ, E) o).Preserves oM (a k) ∧
        (Orientation.ofModel 𝓘(ℝ, E) o).Reverses oN (b k)) :
    ∃ g : N → M, IsMultipleConnectedSum oM oN oM a b id g := by
  let g : N → M := fun y => (fun p : Fin m × E => a p.1 p.2)
    (Function.invFun (fun p : Fin m × E => κ p.1 p.2) y)
  have key : ∀ k z, g (κ k z) = a k z := fun k z =>
    congrArg (fun p : Fin m × E => a p.1 p.2) (Function.leftInverse_invFun hκ' (k, z))
  have hmem : ∀ k z, κ k z ∈ (range fun k => b k 0)ᶜ := fun k z => hr ▸ ⟨(k, z), rfl⟩
  have hex : ∀ y ∉ range fun k => b k 0, ∃ k z, κ k z = y := fun y hy => by
    obtain ⟨p, hp⟩ : y ∈ range fun p : Fin m × E => κ p.1 p.2 := hr ▸ hy
    exact ⟨p.1, p.2, hp⟩
  have hloc : IsLocalDiffeomorphOn I I ∞ g (range fun k => b k 0)ᶜ := by
    rintro ⟨y, hy⟩
    obtain ⟨k, z, rfl⟩ := hex y hy
    change IsLocalDiffeomorphAt I I ∞ g (κ k z)
    exact isLocalDiffeomorphAt_of_eventually_comp_eq (hκ k z) (h1 k z)
      (Filter.Eventually.of_forall (key k))
  refine ⟨g, h1, h2, h3, h4, ho, (Diffeomorph.refl I M ∞).isLocalDiffeomorph.isLocalDiffeomorphOn _,
    injOn_id _, fun x _ => Orientation.preservesAt_id oM x, hloc, ?_, ?_, ?_, ?_⟩
  · intro y hy y' hy' h
    obtain ⟨k, z, rfl⟩ := hex y hy
    obtain ⟨k', z', rfl⟩ := hex y' hy'
    rw [key, key] at h
    obtain ⟨rfl, rfl⟩ := Prod.mk.inj (h2 (a₁ := (k, z)) (a₂ := (k', z')) h)
    rfl
  · intro y hy
    obtain ⟨k, z, rfl⟩ := hex y hy
    obtain ⟨o, hp, hrev⟩ := ho k
    have hκo : (Orientation.ofModel 𝓘(ℝ, E) o).Preserves oN (κ k) :=
      Orientation.reverses_neg_iff.1
        (Orientation.reverses_of_eq_comp_inversion (n := ∞) (by simp) (h3 k) (hκ k) (hg k) hrev)
    have hcomp : (Orientation.ofModel 𝓘(ℝ, E) o).PreservesAt oM (g ∘ κ k) z := by
      rw [show g ∘ κ k = a k from funext (key k)]
      exact hp z
    exact Orientation.PreservesAt.of_comp_right (hκo z) hcomp
      ((hloc ⟨κ k z, hmem k z⟩).mdifferentiableAt (by simp)) ((hκ k z).mdifferentiableAt (by simp))
  · refine eq_univ_of_forall fun x => ?_
    by_cases hx : x ∈ range fun k => a k 0
    · obtain ⟨k, rfl⟩ := hx
      exact .inr ⟨κ k 0, hmem k 0, key k 0⟩
    · exact .inl ⟨x, hx, rfl⟩
  · intro x hx y hy
    obtain ⟨k, z, rfl⟩ := hex y hy
    rw [key]
    constructor
    · rintro rfl
      have hz : z ≠ 0 := by
        rintro rfl
        exact hx ⟨k, rfl⟩
      refine ⟨k, z, hz, rfl, ?_⟩
      rw [hg k _ (inversion_ne_zero hz), EuclideanGeometry.inversion_inversion _ one_ne_zero]
    · rintro ⟨k', z', hz', rfl, h⟩
      rw [hg k' _ (inversion_ne_zero hz'), EuclideanGeometry.inversion_inversion _ one_ne_zero] at h
      obtain ⟨rfl, rfl⟩ := Prod.mk.inj (hκ' (a₁ := (k', z')) (a₂ := (k, z)) h)
      rfl

section Sphere

variable {n : ℕ} [NeZero n]

/-- The sphere without a point is covered by a chart that is matched with a ball around this point by
the inversion, and the ball may be chosen to reverse orientation. -/
theorem exists_sphereCharts {V : Type*} [NormedAddCommGroup V] [InnerProductSpace ℝ V]
    [Fact (finrank ℝ V = n + 1)] (oS : Manifold.Orientation (𝓡 n) (sphere (0 : V) 1))
    (o : _root_.Orientation ℝ (EuclideanSpace ℝ (Fin n))
      (Fin (finrank ℝ (EuclideanSpace ℝ (Fin n))))) :
    ∃ b κ : EuclideanSpace ℝ (Fin n) → sphere (0 : V) 1,
      IsLocalDiffeomorph (𝓡 n) (𝓡 n) ∞ b ∧ Function.Injective b ∧
      IsLocalDiffeomorph (𝓡 n) (𝓡 n) ∞ κ ∧ Function.Injective κ ∧ range κ = {b 0}ᶜ ∧
      (∀ y ≠ 0, b y = κ (EuclideanGeometry.inversion 0 1 y)) ∧
      (Orientation.ofModel (𝓡 n) o).Reverses oS b := by
  have : Nontrivial (EuclideanSpace ℝ (Fin n)) := Module.nontrivial_of_finrank_pos (R := ℝ)
    (by rw [finrank_euclideanSpace_fin]; exact Nat.pos_of_ne_zero (NeZero.ne n))
  have : Nontrivial V := Module.nontrivial_of_finrank_pos (R := ℝ)
    (by rw [(Fact.out : finrank ℝ V = n + 1)]; exact Nat.succ_pos n)
  obtain ⟨v₀, hv₀⟩ := (NormedSpace.sphere_nonempty (x := (0 : V)) (r := 1)).2 zero_le_one
  let v : sphere (0 : V) 1 := ⟨v₀, hv₀⟩
  obtain ⟨o', ho'⟩ := Orientation.exists_ofModel_preserves (n := ∞) (by simp)
    (isLocalDiffeomorph_sphereBall (n := n) v) oS
  rcases _root_.Orientation.eq_or_eq_neg o' o (by simp) with h | h
  · rw [h] at ho'
    refine ⟨sphereBall' v, sphereBall v, isLocalDiffeomorph_sphereBall' v, injective_sphereBall' v,
      isLocalDiffeomorph_sphereBall v, injective_sphereBall v, ?_, fun y hy => ?_,
      Orientation.reverses_of_eq_comp_inversion (n := ∞) (by simp) (isLocalDiffeomorph_sphereBall v)
        (isLocalDiffeomorph_sphereBall' v) (fun x hx => sphereBall_eq_sphereBall'_inversion v hx)
        ho'⟩
    · rw [sphereBall'_zero, range_sphereBall]
    · rw [sphereBall_eq_sphereBall'_inversion v (inversion_ne_zero hy),
        EuclideanGeometry.inversion_inversion _ one_ne_zero]
  · rw [h, ← Orientation.neg_ofModel] at ho'
    refine ⟨sphereBall v, sphereBall' v, isLocalDiffeomorph_sphereBall v, injective_sphereBall v,
      isLocalDiffeomorph_sphereBall' v, injective_sphereBall' v, ?_,
      fun y hy => sphereBall_eq_sphereBall'_inversion v hy, Orientation.neg_preserves_iff.1 ho'⟩
    rw [sphereBall_zero, range_sphereBall']

/-- In a manifold of positive dimension there are two disjoint balls. -/
theorem exists_two_balls (M : Type*) [TopologicalSpace M]
    [ChartedSpace (EuclideanSpace ℝ (Fin n)) M] [IsManifold (𝓡 n) ∞ M] [Nonempty M] :
    ∃ a : Fin 2 → EuclideanSpace ℝ (Fin n) → M, (∀ k, IsLocalDiffeomorph (𝓡 n) (𝓡 n) ∞ (a k)) ∧
      Function.Injective fun p : Fin 2 × EuclideanSpace ℝ (Fin n) => a p.1 p.2 := by
  have : Nontrivial (EuclideanSpace ℝ (Fin n)) := Module.nontrivial_of_finrank_pos (R := ℝ)
    (by rw [finrank_euclideanSpace_fin]; exact Nat.pos_of_ne_zero (NeZero.ne n))
  obtain ⟨i, h1, h2, -⟩ := exists_ballChart (E := EuclideanSpace ℝ (Fin n)) (Classical.arbitrary M)
  obtain ⟨c, hc⟩ := exists_norm_eq (EuclideanSpace ℝ (Fin n)) (zero_le_two (α := ℝ))
  let φ (k : Fin 2) := OpenPartialHomeomorph.univBall ((k : ℕ) • c) 1
  have hφ : ∀ (k : Fin 2) x, φ k x ∈ ball ((k : ℕ) • c) 1 := fun k x => by
    have := (φ k).map_source (x := x) (by simp [φ])
    rwa [OpenPartialHomeomorph.univBall_target _ one_pos] at this
  refine ⟨fun k => i ∘ φ k, fun k x => IsLocalDiffeomorphAt.comp (𝓡 n) M
    ((partialDiffeomorphUnivBall ((k : ℕ) • c) one_pos).isLocalDiffeomorphAt (𝓡 n) (𝓡 n) ∞
      (by simp [partialDiffeomorphUnivBall])) (h1 _), ?_⟩
  rintro ⟨k, x⟩ ⟨l, y⟩ h
  have h3 : φ k x = φ l y := h2 h
  obtain rfl : k = l := by
    by_contra hkl
    have h4 : dist ((k : ℕ) • c) ((l : ℕ) • c) = 2 := by
      fin_cases k <;> fin_cases l <;> simp_all [dist_eq_norm]
    have h5 := mem_ball.1 (hφ k x)
    have h6 := mem_ball.1 (h3 ▸ hφ l y)
    linarith [dist_triangle_left ((k : ℕ) • c) ((l : ℕ) • c) (φ k x)]
  exact Prod.ext rfl ((φ k).injOn (by simp [φ]) (by simp [φ]) h3)

/-- Every manifold of positive dimension is the result of joining it with two spheres along two
balls. -/
theorem isMultipleConnectedSum_two_spheres {M : Type*} [TopologicalSpace M]
    [ChartedSpace (EuclideanSpace ℝ (Fin n)) M] [IsManifold (𝓡 n) ∞ M] [Nonempty M]
    (oM : Manifold.Orientation (𝓡 n) M) {V : Type*} [NormedAddCommGroup V] [InnerProductSpace ℝ V]
    [Fact (finrank ℝ V = n + 1)] (oS : Manifold.Orientation (𝓡 n) (sphere (0 : V) 1)) :
    ∃ (a : Fin 2 → EuclideanSpace ℝ (Fin n) → M)
      (b : Fin 2 → EuclideanSpace ℝ (Fin n) → sphere (0 : V) 1 ⊕ sphere (0 : V) 1)
      (g : sphere (0 : V) 1 ⊕ sphere (0 : V) 1 → M),
      IsMultipleConnectedSum oM (oS.sum oS) oM a b id g := by
  have : Nontrivial (EuclideanSpace ℝ (Fin n)) := Module.nontrivial_of_finrank_pos (R := ℝ)
    (by rw [finrank_euclideanSpace_fin]; exact Nat.pos_of_ne_zero (NeZero.ne n))
  obtain ⟨a, h1, h2⟩ := exists_two_balls (n := n) M
  choose o ho using fun k => Orientation.exists_ofModel_preserves (n := ∞) (by simp) (h1 k) oM
  choose b κ h3 h4 h5 h6 h7 h8 h9 using fun k => exists_sphereCharts oS (o k)
  let i (k : Fin 2) : sphere (0 : V) 1 → sphere (0 : V) 1 ⊕ sphere (0 : V) 1 :=
    if k = 0 then Sum.inl else Sum.inr
  have hi : ∀ k x l y, i k x = i l y ↔ k = l ∧ x = y := by
    intro k x l y
    fin_cases k <;> fin_cases l <;> simp [i]
  have hi' : ∀ y, ∃ k x, i k x = y := by
    rintro (x | x)
    exacts [⟨0, x, rfl⟩, ⟨1, x, rfl⟩]
  have hloc : ∀ k x, IsLocalDiffeomorphAt (𝓡 n) (𝓡 n) ∞ (i k) x := by
    intro k x
    fin_cases k
    exacts [isLocalDiffeomorphAt_inl x, isLocalDiffeomorphAt_inr x]
  refine ⟨a, fun k => i k ∘ b k, self_of_charts (κ := fun k => i k ∘ κ k) h1 h2
    (fun k x => IsLocalDiffeomorphAt.comp (𝓡 n) _ (h3 k x) (hloc k _)) (fun p q h => ?_)
    (fun k x => IsLocalDiffeomorphAt.comp (𝓡 n) _ (h5 k x) (hloc k _)) (fun p q h => ?_) ?_
    (fun k y hy => congrArg (i k) (h8 k y hy)) fun k => ⟨o k, ho k, ?_⟩⟩
  · obtain ⟨k, x⟩ := p
    obtain ⟨l, y⟩ := q
    obtain ⟨rfl, h'⟩ := (hi _ _ _ _).1 h
    exact Prod.ext rfl (h4 k h')
  · obtain ⟨k, x⟩ := p
    obtain ⟨l, y⟩ := q
    obtain ⟨rfl, h'⟩ := (hi _ _ _ _).1 h
    exact Prod.ext rfl (h6 k h')
  · ext y
    obtain ⟨k, x, rfl⟩ := hi' y
    have h10 : x ∈ range (κ k) ↔ x ≠ b k 0 := by
      rw [h7]
      rfl
    constructor
    · rintro ⟨⟨l, z⟩, hz⟩ ⟨l', hl'⟩
      obtain ⟨rfl, rfl⟩ := (hi _ _ _ _).1 hz
      obtain ⟨rfl, h'⟩ := (hi _ _ _ _).1 hl'
      exact h10.1 ⟨z, rfl⟩ h'.symm
    · intro h
      obtain ⟨z, rfl⟩ := h10.2 fun h' => h ⟨k, congrArg (i k) h'.symm⟩
      exact ⟨(k, z), rfl⟩
  · rw [Orientation.Reverses, Orientation.neg_sum]
    fin_cases k
    exacts [(Orientation.preserves_inl_comp_iff _ _ _ _).2 (h9 0),
      (Orientation.preserves_inr_comp_iff _ _ _ _).2 (h9 1)]

end Sphere

/-- A framed link of a 3-manifold, given by solid tori around its components, is carried over to the
result if the solid tori avoid the balls. -/
theorem exists_tube {M N P : Type*} [TopologicalSpace M] [ChartedSpace (EuclideanSpace ℝ (Fin 3)) M]
    [IsManifold (𝓡 3) ∞ M] [TopologicalSpace N] [ChartedSpace (EuclideanSpace ℝ (Fin 3)) N]
    [IsManifold (𝓡 3) ∞ N] [TopologicalSpace P] [ChartedSpace (EuclideanSpace ℝ (Fin 3)) P]
    [IsManifold (𝓡 3) ∞ P] [T2Space P] {oM : Manifold.Orientation (𝓡 3) M}
    {oN : Manifold.Orientation (𝓡 3) N} {oP : Manifold.Orientation (𝓡 3) P} {m l : ℕ}
    {a : Fin m → EuclideanSpace ℝ (Fin 3) → M} {b : Fin m → EuclideanSpace ℝ (Fin 3) → N} {f : M → P}
    {g : N → P} (h : IsMultipleConnectedSum oM oN oP a b f g) {L : Knot.Link (𝓡 3) M l}
    (T : Knot.Tube L) (hT : ∀ i p k, T i p ∉ range (a k)) :
    ∃ (L' : Knot.Link (𝓡 3) P l) (T' : Knot.Tube L'), ∀ i p, T' i p = f (T i p) := by
  have hmem : ∀ i p, T i p ∉ range fun k => a k 0 := fun i p ⟨k, hk⟩ => hT i p k ⟨0, hk⟩
  have hf : ∀ i p, IsLocalDiffeomorphAt (𝓡 3) (𝓡 3) ∞ f (T i p) := fun i p => h.left ⟨_, hmem i p⟩
  have hL : ∀ i t, IsLocalDiffeomorphAt (𝓡 3) (𝓡 3) ∞ f (L i t) := fun i t => T.core i t ▸ hf i _
  have hinj : ∀ {x}, IsLocalDiffeomorphAt (𝓡 3) (𝓡 3) ∞ f x →
      Function.Injective (mfderiv (𝓡 3) (𝓡 3) f x) := fun hx => by
    rw [← hx.mfderivToContinuousLinearEquiv_coe (by simp)]
    exact (hx.mfderivToContinuousLinearEquiv (by simp)).injective
  let L' : Knot.Link (𝓡 3) P l :=
    { toFun i t := f (L i t)
      contMDiff' i t := (hL i t).contMDiffAt.comp t (L.contMDiff i t)
      periodic' i t := congrArg f (L.periodic i t)
      mfderiv_ne_zero' i t h0 := by
        have h1 : mfderiv 𝓘(ℝ, ℝ) (𝓡 3) (f ∘ L i) t = 0 := h0
        rw [mfderiv_comp t ((hL i t).mdifferentiableAt (by simp))
          ((L.contMDiff i).mdifferentiable (by simp) t)] at h1
        refine L.mfderiv_ne_zero i t (ContinuousLinearMap.ext fun v => hinj (hL i t) ?_)
        have h2 : mfderiv (𝓡 3) (𝓡 3) f (L i t) (mfderiv 𝓘(ℝ, ℝ) (𝓡 3) (L i) t v) = 0 :=
          congrArg (fun φ => φ v) h1
        rw [h2]
        exact (map_zero _).symm
      injective' i j s t h0 := by
        rw [← T.core, ← T.core] at h0
        have h1 := h.left_injOn (hmem i _) (hmem j _) h0
        rw [T.core, T.core] at h1
        exact L.injective h1 }
  refine ⟨L', ⟨fun i p => f (T i p), fun i p => (hf i p).contMDiffAt.comp p (T.contMDiff i p),
    fun i t w => congrArg f (T.periodic i t w), fun i p => ?_,
    fun i j s t w w' h0 => T.injective (h.left_injOn (hmem i _) (hmem j _) h0),
    fun i t => congrArg f (T.core i t)⟩, fun _ _ => rfl⟩
  have h1 : mfderiv (𝓘(ℝ, ℝ).prod 𝓘(ℝ, ℂ)) (𝓡 3) (f ∘ T i) p =
      (mfderiv (𝓡 3) (𝓡 3) f (T i p)).comp (mfderiv (𝓘(ℝ, ℝ).prod 𝓘(ℝ, ℂ)) (𝓡 3) (T i) p) :=
    mfderiv_comp p ((hf i p).mdifferentiableAt (by simp))
      ((T.contMDiff i).mdifferentiable (by simp) p)
  change Function.Injective (mfderiv (𝓘(ℝ, ℝ).prod 𝓘(ℝ, ℂ)) (𝓡 3) (f ∘ T i) p)
  rw [h1]
  exact (hinj (hf i p)).comp (T.mfderiv_injective i p)

end Published3.MultipleConnectedSumSanity
