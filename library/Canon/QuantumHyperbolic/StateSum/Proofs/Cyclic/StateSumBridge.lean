/-
The state sum of a D-triangulation as the cyclic state sum of its complex.
-/
import Canon.Lemmas.SpineCalculus.Dilogarithm.Homogeneous
import Canon.QuantumHyperbolic.StateSum.Proofs.Cyclic.EdgeCount
import Canon.QuantumHyperbolic.StateSum.Proofs.Cyclic.Passes
import Canon.QuantumHyperbolic.StateSum.Proofs.Cyclic.ChargeInvariance
import Canon.Lemmas.SpineCalculus.DTriangulation.LinkDegree
import Canon.Lemmas.SpineCalculus.QuasiRegular.Numberings
import Canon.RelativeModular.Spherical.StateSum.Proofs.Transport.Triangulation

/-!
# The state sum as a cyclic state sum

A D-triangulation carried to a model in which its local orientations are read by an orientation
of the tangent spaces gives, for every positive numbering, a complex with a listing and a charge
modulo `N` whose decorated cyclic sum is the state sum up to a phase, for every decoration with
the squared brackets of the idealization. For a lift of the decoration the state sum is the lifted
sum itself, each edge having one lower end in the branching. On this complex all charges give the
same sum.

## Main definitions and results

* `SpineCalculus.modelHTriangulation`: the H-triangulation in the model.
* `SpineCalculus.isFull_of_sqBracket_eq`: such a decoration is full.
* `SpineCalculus.phaseEq_stateSum_decoratedSum`: the state sum.
* `SpineCalculus.stateSum_eq_liftedSum`: the state sum of a lift.
* `SpineCalculus.phaseEq_decoratedSum_of_charge`, `rootEq_liftedSum_of_charge`: independence of the
  charge.
-/

noncomputable section

open Set TuraevViro QuantumHyperbolic AlgebraicTopology
open scoped Classical Manifold

universe u

namespace SpineCalculus

open Dilogarithm

/-- The powers of numbers on the edges with the totals of a charge as exponents. -/
theorem TetComplex.prod_zpow_total {K : TetComplex} {N : ℕ} (r : K.Edge → ℂ) :
    (∏ E, r E ^ (if E ∈ K.link then (0 : ℤ) else 2)) ^ (N / 2) =
      ∏ E ∈ Finset.univ.filter (· ∉ K.link), r E ^ (2 * (N / 2)) := by
  simp only [Finset.prod_filter, ite_not]
  rw [← Finset.prod_pow]
  refine Finset.prod_congr rfl fun E _ => ?_
  split_ifs
  · simp
  · rw [pow_mul]; norm_cast

/-- When every edge has one lower end in the listings, a lifted sum is the product of the scalars of
integral charges with the totals of a charge times the contracted kernels. -/
theorem TetComplex.Decoration.IsLift.liftedSum_eq_kernelSum {K : TetComplex} {N : ℕ} [NeZero N]
    (hN : Odd N) {D : K.Decoration} {V : K.Vertex → Fin 2 → ℂ} (hV : D.IsLift V) (hD : D.IsFull)
    (ℓ : K.Tet → Equiv.Perm (Fin 4))
    (hlow : ∀ t t' p q p' q', p < q → p' < q' → K.listEdge ℓ t p q = K.listEdge ℓ t' p' q' →
      K.vertex t (ℓ t p) = K.vertex t' (ℓ t' p'))
    (c : K.Tet → Fin 4 → Fin 4 → ZMod N) (d : K.Tet → Fin 3 → ℤ)
    (hd : ∀ t, d t 0 + d t 1 + d t 2 = 1)
    (hm : ∀ E, K.edgePairing ℓ d (fun x => if x = E then (1 : ℤ) else 0) =
      if E ∈ K.link then 0 else 2) :
    D.liftedSum N ℓ V c = ((N : ℂ) ^ Fintype.card K.Vertex)⁻¹ *
      ((∏ t, chargeScalar N (liftRoots N ℓ V t) (d t 0) (d t 1)) *
        TetComplex.kernelSum K ℓ N (liftRoots N ℓ V) (K.typeCharge ℓ c)) := by
  obtain ⟨g, hg0, hgsq, hq⟩ := hV.exists_edgeNumbers hN hD ℓ hlow
  have hsquare : ∏ E ∈ Finset.univ.filter (· ∉ K.link), D.edgeRoot N E ^ (2 * (N / 2)) =
      ∏ E ∈ Finset.univ.filter (· ∉ K.link), g E ^ (2 * (N / 2)) :=
    Finset.prod_congr rfl fun E _ => by rw [pow_mul, pow_mul, hgsq]
  rw [liftedSum, TetComplex.cyclicSum, TetComplex.cyclicContraction_eq_kernelSum, hsquare,
    ← TetComplex.prod_zpow_total,
    TetComplex.prod_chargeScalar_eq g hg0 hq d hd _ hm]
  ring

variable {W : Type u} [TopologicalSpace W] [T2Space W] {L : Set W} {x₀ : W}
  {ρ : FundamentalGroup W x₀ →* PSL2} (T : DTriangulation W L ρ) (hL : IsTameLink L)
  {M : Type} [TopologicalSpace M] (e : W ≃ₜ M)

/-- The H-triangulation of a D-triangulation carried to the model. -/
def modelHTriangulation : HTriangulation M (e '' L) :=
  imageHTriangulation (T.toHTriangulation hL) e rfl

omit [T2Space W] in
/-- The squared bracket of two corners of a tetrahedron. -/
theorem sq_det2_bracket (t : T.tri.Tet) (a b : Fin 4) (c : Fin 4) :
    det2 (moveVec (T.z t c a) ![0, 1]) (moveVec (T.z t c b) ![0, 1]) ^ 2 =
      det2 ![0, 1] (moveVec (T.z t a b) ![0, 1]) ^ 2 := by
  obtain ⟨ε, hε, hmul⟩ := moveVec_mul (T.z t c a) (T.z t a b) ![0, 1]
  rw [T.isCocycle.1] at hmul
  rw [hmul, ← one_smul ℂ (moveVec (T.z t c a) ![0, 1]), det2_smul_smul,
    det2_moveVec, one_mul, mul_pow, hε, one_mul]

variable [ChartedSpace (EuclideanSpace ℝ (Fin 3)) M] [IsManifold (𝓡 3) 1 M]
  {o : Manifold.Orientation (𝓡 3) M}
  {π : (modelHTriangulation T hL e).tri.Tet → Equiv.Perm (Fin 4)}
  {hπ : (modelHTriangulation T hL e).tri.IsPositiveNumbering o π}

/-- The places of the branching among the positions of the numbering. -/
def branchListing (T : DTriangulation W L ρ) (π : T.tri.Tet → Equiv.Perm (Fin 4)) (t : T.tri.Tet) :
    Equiv.Perm (Fin 4) :=
  (π t).symm * (T.rank t).symm

/-- The branching is a listing. -/
theorem isListing_branchListing : (toTetComplex _ hπ).IsListing (branchListing T π) := by
  intro f b c hb hc
  have key : ∀ d : Fin 4, d ≠ (π (T.tri.side (f, false)).1).symm (T.tri.side (f, false)).2 →
      π (T.tri.side (f, false)).1 d ≠ (T.tri.side (f, false)).2 := fun d hd h =>
    hd ((π (T.tri.side (f, false)).1).eq_symm_apply.2 h)
  have e : ∀ t d, ((π t).symm * (T.rank t).symm).symm d = T.rank t (π t d) := fun t d => by
    simp [Equiv.Perm.mul_def]
  have h := T.isBranching f _ _ (key b hb) (key c hc)
  show ((π (T.tri.side (f, true)).1).symm * (T.rank (T.tri.side (f, true)).1).symm).symm
      (((π (T.tri.side (f, true)).1).symm * T.tri.perm f * π (T.tri.side (f, false)).1) b) <
      ((π (T.tri.side (f, true)).1).symm * (T.rank (T.tri.side (f, true)).1).symm).symm
      (((π (T.tri.side (f, true)).1).symm * T.tri.perm f * π (T.tri.side (f, false)).1) c) ↔
    ((π (T.tri.side (f, false)).1).symm * (T.rank (T.tri.side (f, false)).1).symm).symm b <
      ((π (T.tri.side (f, false)).1).symm * (T.rank (T.tri.side (f, false)).1).symm).symm c
  have e' : ∀ d, ((π (T.tri.side (f, true)).1).symm *
      (T.rank (T.tri.side (f, true)).1).symm).symm
        (((π (T.tri.side (f, true)).1).symm * T.tri.perm f * π (T.tri.side (f, false)).1) d) =
      T.rank (T.tri.side (f, true)).1 (T.tri.perm f (π (T.tri.side (f, false)).1 d)) := fun d =>
    (e _ _).trans (congrArg (T.rank _) ((π (T.tri.side (f, true)).1).apply_symm_apply _))
  exact (iff_of_eq (congrArg₂ (· < ·) (e' b) (e' c))).trans
    (h.trans (iff_of_eq (congrArg₂ (· < ·) (e _ b) (e _ c))).symm)

/-- The edge between two places of the branching. -/
theorem listEdge_branchListing (t : T.tri.Tet) (p q : Fin 4) :
    (toTetComplex _ hπ).listEdge (branchListing T π) t p q =
      edgeOf (modelHTriangulation T hL e).tri t (T.vertex t p) (T.vertex t q) := by
  show edgeOf _ t (π t (branchListing T π t p)) (π t (branchListing T π t q)) = _
  simp [branchListing, Equiv.Perm.mul_def, DTriangulation.vertex]
  rfl

/-- The face opposite to a place of the branching. -/
theorem listFace_branchListing (t : T.tri.Tet) (p : Fin 4) :
    (toTetComplex _ hπ).listFace (branchListing T π) t p = T.oppositeFace t p := by
  show ((numberedSide (modelHTriangulation T hL e) π).symm (t, branchListing T π t p)).1 = _
  simp [numberedSide, branchListing, Equiv.Perm.mul_def, DTriangulation.oppositeFace,
    DTriangulation.vertex]
  rfl

/-- An edge has one lower end in the branching. -/
theorem vertex_eq_of_listEdge_eq {t t' : T.tri.Tet} {p q p' q' : Fin 4} (h : p < q) (h' : p' < q')
    (he : (toTetComplex _ hπ).listEdge (branchListing T π) t p q =
      (toTetComplex _ hπ).listEdge (branchListing T π) t' p' q') :
    (toTetComplex _ hπ).vertex t (branchListing T π t p) =
      (toTetComplex _ hπ).vertex t' (branchListing T π t' p') := by
  let H := modelHTriangulation T hL e
  have hv : ∀ (t : T.tri.Tet) p, (toTetComplex _ hπ).vertex t (branchListing T π t p) =
      cornerVertex H t (T.vertex t p) := fun t p =>
    congrArg (cornerVertex H t) ((π t).apply_symm_apply _)
  refine (hv t p).trans (Eq.trans ?_ (hv t' p').symm)
  replace he := (edgeOf_eq (T := H.tri) (t := t) ((T.rank t).symm.injective.ne h.ne)).symm.trans
    (((listEdge_branchListing T hL e t p q).symm.trans
      (he.trans (listEdge_branchListing T hL e t' p' q'))).trans
      (edgeOf_eq ((T.rank t').symm.injective.ne h'.ne)))
  let S : H.tri.Tet × TetEdge → Prop := fun x => ∃ a ∈ x.2.1,
    (∀ b ∈ x.2.1, T.rank x.1 a ≤ T.rank x.1 b) ∧
      cornerVertex H x.1 a = cornerVertex H t (T.vertex t p)
  have step : ∀ x y, H.tri.EdgeStep x y → (S x ↔ S y) := by
    rintro ⟨u, s⟩ ⟨u', s'⟩ ⟨f, h1, h2, h3, h4⟩
    dsimp only at h1 h2 h3 h4
    subst h1 h3
    have hmem : ∀ b ∈ s.1, b ≠ (T.tri.side (f, false)).2 := fun b hb e => h2 (e ▸ hb)
    have hle : ∀ a ∈ s.1, ∀ b ∈ s.1, (T.rank (T.tri.side (f, true)).1 (T.tri.perm f a) ≤
          T.rank (T.tri.side (f, true)).1 (T.tri.perm f b) ↔
        T.rank (T.tri.side (f, false)).1 a ≤ T.rank (T.tri.side (f, false)).1 b) :=
      fun a ha b hb => by
        rw [← not_lt, ← not_lt, T.isBranching f b a (hmem b hb) (hmem a ha)]
    have hc : ∀ a ∈ s.1, cornerVertex H (T.tri.side (f, true)).1 (T.tri.perm f a) =
        cornerVertex H (T.tri.side (f, false)).1 a := fun a ha =>
      Subtype.ext (cornerPoint_perm H.quasiRegular f (hmem a ha))
    constructor
    · rintro ⟨a, ha, hmin, hva⟩
      refine ⟨T.tri.perm f a, h4 ▸ Finset.mem_image_of_mem _ ha, fun b hb => ?_,
        (hc a ha).trans hva⟩
      obtain ⟨b, hb', rfl⟩ := Finset.mem_image.1 (h4 ▸ hb)
      exact (hle a ha b hb').2 (hmin b hb')
    · rintro ⟨a, ha, hmin, hva⟩
      obtain ⟨a, ha', rfl⟩ := Finset.mem_image.1 (h4 ▸ ha)
      exact ⟨a, ha', fun b hb => (hle a ha' b hb).1
        (hmin _ (h4 ▸ Finset.mem_image_of_mem _ hb)), (hc a ha').symm.trans hva⟩
  have hS : S (t, ⟨{T.vertex t p, T.vertex t q},
      Finset.card_pair ((T.rank t).symm.injective.ne h.ne)⟩) :=
    ⟨T.vertex t p, Finset.mem_insert_self .., fun b hb => by
      rcases Finset.mem_insert.1 hb with rfl | hb
      · exact le_rfl
      · rw [Finset.mem_singleton.1 hb]
        simpa [DTriangulation.vertex] using h.le, rfl⟩
  obtain ⟨a, ha, hmin, hva⟩ := (QuotInvariant.iff_of_mk_eq step he).1 hS
  rcases Finset.mem_insert.1 ha with rfl | ha
  · exact hva.symm
  · have := hmin (T.vertex t' p') (Finset.mem_insert_self ..)
    rw [Finset.mem_singleton.1 ha] at this
    simp [DTriangulation.vertex] at this
    exact absurd this (not_le.2 h')

variable {D : (toTetComplex _ hπ).Decoration}
  (hD : ∀ t a b, a ≠ b → D.sqBracket (edgeOf (modelHTriangulation T hL e).tri t a b) =
    det2 ![0, 1] (moveVec (T.z t a b) ![0, 1]) ^ 2)

include hD in
/-- A decoration with the squared brackets of the idealization is full. -/
theorem isFull_of_sqBracket_eq : D.IsFull := fun E => by
  obtain ⟨t, a, b, hab, rfl⟩ := exists_edgeOf_eq E
  rw [hD t a b hab, ← sq_det2_bracket T t a b ((T.rank t).symm 0)]
  have h := T.full t (T.rank t a) (T.rank t b) ((T.rank t).injective.ne hab)
  rw [Equiv.symm_apply_apply, Equiv.symm_apply_apply] at h
  exact pow_ne_zero 2 h

variable {N : ℕ} [NeZero N]

omit [NeZero N] in
include hD in
/-- Roots with the squares of those of the decoration and powers of sum zero are those of the state
sum up to one factor. -/
theorem exists_eq_smul_numeratorRoot (hN : Odd N) (t : T.tri.Tet) {y : Fin 3 → ℂ}
    (hy : ∀ i, y i ^ 2 =
      (toTetComplex _ hπ).tetRoots N (branchListing T π) (D.edgeRoot N) t i ^ 2)
    (hsum : y 0 ^ N + y 1 ^ N + y 2 ^ N = 0) :
    ∃ s : ℂ, s ≠ 0 ∧ y = fun i => s * numeratorRoot T N t i := by
  rw [numeratorRoot_eq_quadRoot_div T hN t]
  set x : Fin 4 → Fin 2 → ℂ := fun k =>
    moveVec (T.z t (T.vertex t 0) (T.vertex t k)) ![0, 1]
  have hr : ∀ p q, p ≠ q →
      D.edgeRoot N ((toTetComplex _ hπ).listEdge (branchListing T π) t p q) ^ 2 =
        Dilogarithm.edgeRoot N (det2 (x p) (x q)) ^ 2 := fun p q hpq => by
    rw [listEdge_branchListing, TetComplex.Decoration.edgeRoot,
      hD t (T.vertex t p) (T.vertex t q) ((T.rank t).symm.injective.ne hpq),
      ← sq_det2_bracket T t _ _ (T.vertex t 0), edgeRoot_sq]
  have hsq : ∀ i, y i ^ 2 = quadRoot N x i ^ 2 := fun i => by
    refine (hy i).trans ((signedTriple_sq _ _ _ _ i).trans ?_)
    fin_cases i <;>
      simp [quadRoot, mul_pow, hr 0 1 (by decide), hr 2 3 (by decide), hr 1 2 (by decide),
        hr 0 3 (by decide), hr 0 2 (by decide), hr 1 3 (by decide)]
  have hx' : ∀ j k, j ≠ k → det2 (x j) (x k) ≠ 0 := fun j k h => T.full t j k h
  obtain ⟨s, hs, h⟩ :=
    eq_mul_of_sq_eq hN (quadRoot_ne_zero hN hx') hsq (quadRoot_pow_sum hN x) hsum
  have hd : T.denominator t ^ (N : ℂ)⁻¹ ≠ 0 := (Complex.cpow_ne_zero_iff).2
    (Or.inl (Finset.prod_ne_zero_iff.2 fun k _ => T.ne_infty t k))
  refine ⟨s * T.denominator t ^ (N : ℂ)⁻¹, mul_ne_zero hs hd, funext fun i => ?_⟩
  rw [h i, mul_assoc, mul_div_cancel₀ _ hd]

/-- The points at the corners are as many as the vertices. -/
theorem card_vertex_toTetComplex :
    Nat.card T.tri.Vertex = Fintype.card (toTetComplex _ hπ).Vertex := by
  let H := modelHTriangulation T hL e
  let R := fun x y : {x : T.tri.Tet × Fin 4 // ¬ T.tri.ideal x.1 x.2} =>
    T.tri.VertexStep x.1 y.1
  let f : T.tri.Vertex → cornerSet H := Quot.lift (fun x => cornerVertex H x.1.1 x.1.2)
    fun x y ⟨g, h1, h2, h3⟩ => by
      refine Subtype.ext ?_
      change cornerPoint H.quasiRegular x.1.1 x.1.2 = cornerPoint H.quasiRegular y.1.1 y.1.2
      rw [h3, h1]
      exact (cornerPoint_perm H.quasiRegular g h2).symm
  rw [← Nat.card_eq_fintype_card]
  refine Nat.card_congr (Equiv.ofBijective f ⟨?_, ?_⟩)
  · rintro ⟨x⟩ ⟨y⟩ h
    let mk : T.tri.Tet × Fin 4 → T.tri.Vertex := fun p =>
      Quot.mk R ⟨(p.1, π p.1 p.2), T.not_ideal _ _⟩
    have key := hasConnectedStars_toTetComplex hπ (x.1.1, (π x.1.1).symm x.1.2)
      (y.1.1, (π y.1.1).symm y.1.2) (by simpa [f, cornerVertex, Subtype.ext_iff] using h)
    have step : ∀ p q, Relation.EqvGen (fun p q : T.tri.Tet × Fin 4 => ∃ g,
        p.1 = ((toTetComplex _ hπ).side (g, false)).1 ∧
          p.2 ≠ ((toTetComplex _ hπ).side (g, false)).2 ∧
            q = (((toTetComplex _ hπ).side (g, true)).1, (toTetComplex _ hπ).perm g p.2)) p q →
        mk p = mk q := by
      intro p q hpq
      induction hpq with
      | rel p q hpq =>
        obtain ⟨g, h1, h2, rfl⟩ := hpq
        obtain ⟨t, i⟩ := p
        change t = (T.tri.side (g, false)).1 at h1
        subst h1
        refine Quot.sound ⟨g, rfl, fun h => h2 ?_, Prod.ext rfl ?_⟩
        · exact (π (T.tri.side (g, false)).1).eq_symm_apply.2 h
        · exact (π (T.tri.side (g, true)).1).apply_symm_apply
            (T.tri.perm g (π (T.tri.side (g, false)).1 i))
      | refl p => rfl
      | symm p q _ ih => exact ih.symm
      | trans p q r _ _ ih ih' => exact ih.trans ih'
    simpa [mk] using step _ _ key
  · rintro ⟨_, ⟨t, a⟩, rfl⟩
    exact ⟨Quot.mk _ ⟨(t, a), T.not_ideal t a⟩, rfl⟩

/-- The charges of the D-triangulation modulo `N`. -/
def chargeResidue (T : DTriangulation W L ρ) (π : T.tri.Tet → Equiv.Perm (Fin 4)) (N : ℕ)
    (t : T.tri.Tet) (i j : Fin 4) : ZMod N :=
  (chargeBetween (H := modelHTriangulation T hL e) T.charge π t i j : ℤ)

omit [ChartedSpace (EuclideanSpace ℝ (Fin 3)) M] [IsManifold (𝓡 3) 1 M] in
/-- Opposite values of a charge agree and those at a vertex have sum one. -/
theorem chargeBetween_opposite (t : T.tri.Tet) (τ : Equiv.Perm (Fin 4)) :
    chargeBetween (H := modelHTriangulation T hL e) T.charge π t (τ 0) (τ 1) =
        chargeBetween (H := modelHTriangulation T hL e) T.charge π t (τ 2) (τ 3) ∧
      chargeBetween (H := modelHTriangulation T hL e) T.charge π t (τ 0) (τ 1) +
          chargeBetween (H := modelHTriangulation T hL e) T.charge π t (τ 0) (τ 2) +
          chargeBetween (H := modelHTriangulation T hL e) T.charge π t (τ 0) (τ 3) = 1 := by
  have h := fun (i j : Fin 4) (h : i ≠ j) =>
    chargeBetween_eq (H := modelHTriangulation T hL e) (π := π) T.charge t
      (τ.injective.ne h)
  rw [h 0 1 (by decide), h 2 3 (by decide), h 0 2 (by decide), h 0 3 (by decide)]
  let σ : Equiv.Perm (Fin 4) := τ.trans (π t)
  have key : ∀ σ : Equiv.Perm (Fin 4), Disjoint ({σ 0, σ 1} : Finset (Fin 4)) {σ 2, σ 3} ∧
      Finset.univ.filter (fun s : Finset (Fin 4) => s.card = 2 ∧ σ 0 ∈ s) =
        {{σ 0, σ 1}, {σ 0, σ 2}, {σ 0, σ 3}} := by decide
  refine ⟨T.isIntegralCharge.1 t _ _ (key σ).1, ?_⟩
  rw [← T.isIntegralCharge.2.1 t (σ 0)]
  have hcard := fun i j (h : i ≠ j) => Finset.card_pair (σ.injective.ne h)
  rw [show Finset.univ.filter (fun s : TetEdge => σ 0 ∈ s.1) =
      {⟨{σ 0, σ 1}, hcard 0 1 (by decide)⟩, ⟨{σ 0, σ 2}, hcard 0 2 (by decide)⟩,
        ⟨{σ 0, σ 3}, hcard 0 3 (by decide)⟩} from
    Finset.map_injective (Function.Embedding.subtype _) (by
      rw [show (Finset.univ.filter fun s : TetEdge => σ 0 ∈ s.1).map
          (Function.Embedding.subtype _) =
          Finset.univ.filter (fun s : Finset (Fin 4) => s.card = 2 ∧ σ 0 ∈ s) by
        ext s; simp [and_comm]]
      simpa using (key σ).2)]
  have hne : ∀ i j k : Fin 4, i ≠ j → i ≠ k → j ≠ k →
      ({σ i, σ j} : Finset (Fin 4)) ≠ {σ i, σ k} := fun i j k hij hik hjk h => by
    have : σ j ∈ ({σ i, σ k} : Finset (Fin 4)) := h ▸ by simp
    simp [σ.injective.eq_iff, hij.symm, hjk] at this
  rw [Finset.sum_insert (by simp [Subtype.ext_iff, hne 0 1 2, hne 0 1 3]),
    Finset.sum_insert (by simp [Subtype.ext_iff, hne 0 2 3]), Finset.sum_singleton, add_assoc]
  rfl

omit [NeZero N] in
/-- The residues of the charges form a charge modulo `N` of the complex. -/
theorem isChargeMod_chargeResidue :
    (toTetComplex _ hπ).IsChargeMod N (chargeResidue hL e T π N) := by
  refine ⟨fun t a b h => congrArg Int.cast (chargeBetween_swap _ t h), fun t τ => ?_, fun E => ?_⟩
  · obtain ⟨h1, h2⟩ := chargeBetween_opposite T hL e (π := π) t τ
    exact ⟨congrArg Int.cast h1, by
      simp only [chargeResidue, ← Int.cast_add, h2, Int.cast_one]⟩
  · have h := congrArg (fun x : ℤ => (x : ZMod N))
      (edgeTotal_chargeBetween hπ (c := T.charge) T.isIntegralCharge E)
    simp only [TetComplex.edgeTotal, Int.cast_sum, apply_ite Int.cast, Int.cast_zero,
      Int.cast_ofNat] at h ⊢
    exact h

include hD in
/-- The state sum through the scalars and the kernels of roots with the squares of those of the
decoration and powers of sum zero. -/
theorem stateSum_eq_kernelSum (hN : Odd N) {μ : TopManifold.ROrientation ℤ 3 W}
    (hpos : ∀ t, IsPositive T μ t ↔ Equiv.Perm.sign (branchListing T π t) = 1)
    {q : T.tri.Tet → Fin 3 → ℂ}
    (hq : ∀ t i, q t i ^ 2 =
      (toTetComplex _ hπ).tetRoots N (branchListing T π) (D.edgeRoot N) t i ^ 2)
    (hsum : ∀ t, q t 0 ^ N + q t 1 ^ N + q t 2 ^ N = 0) :
    stateSum T N μ = ((N : ℂ) ^ Fintype.card (toTetComplex _ hπ).Vertex)⁻¹ *
      ((∏ t, chargeScalar N (q t)
          (chargeBetween (H := modelHTriangulation T hL e) T.charge π t
            (branchListing T π t 0) (branchListing T π t 1))
          (chargeBetween (H := modelHTriangulation T hL e) T.charge π t
            (branchListing T π t 1) (branchListing T π t 2))) *
        TetComplex.kernelSum (toTetComplex _ hπ) (branchListing T π) N q
          ((toTetComplex _ hπ).typeCharge (branchListing T π) (chargeResidue hL e T π N))) := by
  set ℓ := branchListing T π
  set d := chargeBetween (H := modelHTriangulation T hL e) T.charge π
  choose s hs hqs using fun t =>
    exists_eq_smul_numeratorRoot T hL e hD hN t (hq t) (hsum t)
  -- the charges of the state sum
  have hc : ∀ t (j k : Fin 4) (h : j ≠ k), T.charge t (T.orderedEdge t j k h) =
      d t (ℓ t j) (ℓ t k) := fun t j k h => by
    simp only [d]
    rw [chargeBetween_eq (π := π) T.charge t ((ℓ t).injective.ne h)]
    exact congrArg (T.charge t) (Subtype.ext (by
      simp [ℓ, branchListing, DTriangulation.orderedEdge, DTriangulation.vertex,
        Equiv.Perm.mul_def]))
  -- each tetrahedron
  have hterm : ∀ (σ : T.tri.Face → ZMod N) (t : T.tri.Tet),
      symDilog N (T.chargedTetrahedron μ t) (T.roots N μ t)
        (σ (T.oppositeFace t 3)) (σ (T.oppositeFace t 1))
        (σ (T.oppositeFace t 2)) (σ (T.oppositeFace t 0)) (T.turn N μ t) =
      chargeScalar N (q t) (d t (ℓ t 0) (ℓ t 1)) (d t (ℓ t 1) (ℓ t 2)) *
        chargeKernel N (Equiv.Perm.sign (ℓ t) = 1) (q t)
          ((toTetComplex _ hπ).typeCharge ℓ (chargeResidue hL e T π N) t 0)
          ((toTetComplex _ hπ).typeCharge ℓ (chargeResidue hL e T π N) t 1)
          (σ ((toTetComplex _ hπ).listFace ℓ t 3)) (σ ((toTetComplex _ hπ).listFace ℓ t 1))
          (σ ((toTetComplex _ hπ).listFace ℓ t 2))
          (σ ((toTetComplex _ hπ).listFace ℓ t 0)) := fun σ t => by
    rw [symDilog_eq]
    rw [show (T.chargedTetrahedron μ t).edgeCharge 0 = T.charge t (T.orderedEdge t 0 1 (by decide))
        from rfl, show (T.chargedTetrahedron μ t).edgeCharge 1 =
          T.charge t (T.orderedEdge t 1 2 (by decide)) from rfl, T.turn_roots]
    rw [hc t 0 1 (by decide), hc t 1 2 (by decide), ← dilogEntry_smul _ (hs t), ← hqs t,
      dilogEntry]
    simp only [ℓ, listFace_branchListing, TetComplex.typeCharge, chargeResidue, d,
      Matrix.cons_val_zero, Matrix.cons_val_one]
    congr! 2
    exact (T.index_chargedTetrahedron_eq_one_iff μ t).trans (hpos t)
  unfold stateSum
  rw [card_vertex_toTetComplex T hL e (hπ := hπ)]
  simp only [hterm, Finset.prod_mul_distrib, ← Finset.mul_sum]
  rfl

/-- The totals of the charges at the edges. -/
theorem edgePairing_chargeBetween (E : (toTetComplex _ hπ).Edge) :
    (toTetComplex _ hπ).edgePairing (branchListing T π)
        ((toTetComplex _ hπ).typeCharge (branchListing T π)
          (chargeBetween (H := modelHTriangulation T hL e) T.charge π))
        (fun x => if x = E then (1 : ℤ) else 0) =
      (if E ∈ (toTetComplex _ hπ).link then 0 else 2) :=
  (TetComplex.edgePairing_single (K := toTetComplex _ hπ) (ℓ := branchListing T π) _
    (fun t _ _ h => chargeBetween_swap _ t h)
    (fun t τ => (chargeBetween_opposite T hL e (π := π) t τ).1) E).trans
    (edgeTotal_chargeBetween hπ T.isIntegralCharge E)

/-- The charges of the three types of a tetrahedron have sum one. -/
theorem sum_typeCharge_chargeBetween (t : T.tri.Tet) :
    (toTetComplex _ hπ).typeCharge (branchListing T π)
        (chargeBetween (H := modelHTriangulation T hL e) T.charge π) t 0 +
      (toTetComplex _ hπ).typeCharge (branchListing T π)
        (chargeBetween (H := modelHTriangulation T hL e) T.charge π) t 1 +
      (toTetComplex _ hπ).typeCharge (branchListing T π)
        (chargeBetween (H := modelHTriangulation T hL e) T.charge π) t 2 = 1 := by
  have h1 := chargeBetween_opposite T hL e (π := π) t (branchListing T π t)
  have h2 := (chargeBetween_opposite T hL e (π := π) t
    (((Equiv.swap 2 3).trans (Equiv.swap 1 3)).trans (branchListing T π t))).1
  simp [Equiv.trans_apply, Equiv.swap_apply_def] at h2
  simp only [TetComplex.typeCharge, Matrix.cons_val_zero, Matrix.cons_val_one, Matrix.cons_val]
  linarith [h1.2]

include hD in
/-- **The state sum.** The decorated sum with the listing of the branching and the residues of
the charges is the state sum up to a phase. -/
theorem phaseEq_stateSum_decoratedSum (hN : Odd N) {μ : TopManifold.ROrientation ℤ 3 W}
    (hpos : ∀ t, IsPositive T μ t ↔ Equiv.Perm.sign (branchListing T π t) = 1) :
    PhaseEq N (stateSum T N μ)
      (D.decoratedSum N (branchListing T π) (chargeResidue hL e T π N)) := by
  have hroot := TetComplex.Decoration.isRootSystem_edgeRoot (N := N)
    (isFull_of_sqBracket_eq T hL e hD)
  rw [stateSum_eq_kernelSum T hL e hD hN hpos
    (q := (toTetComplex _ hπ).tetRoots N (branchListing T π) (D.edgeRoot N)) (fun _ _ => rfl)
    fun t => (hroot.tetRoots_spec hN (branchListing T π) t).1]
  unfold TetComplex.Decoration.decoratedSum TetComplex.cyclicSum
  erw [TetComplex.cyclicContraction_eq_kernelSum]
  rw [mul_assoc ((N : ℂ) ^ _)⁻¹, ← mul_assoc (∏ _ ∈ _, _)⁻¹]
  refine (PhaseEq.refl _).mul (PhaseEq.mul ?_ (PhaseEq.refl _))
  rw [mul_comm (∏ _ ∈ _, _)⁻¹, ← TetComplex.prod_zpow_total]
  refine TetComplex.phaseEq_prod_chargeScalar (K := toTetComplex _ hπ) (D.edgeRoot N) hroot.1 _
    (fun t i => ?_) _ (sum_typeCharge_chargeBetween T hL e) _ (edgePairing_chargeBetween T hL e)
  refine (signedTriple_sq _ _ _ _ i).trans ?_
  fin_cases i <;> rfl

include hD in
/-- **The state sum of a lift.** The lifted sum with the listing of the branching and the residues
of the charges is the state sum. -/
theorem stateSum_eq_liftedSum (hN : Odd N) {μ : TopManifold.ROrientation ℤ 3 W}
    (hpos : ∀ t, IsPositive T μ t ↔ Equiv.Perm.sign (branchListing T π t) = 1)
    {V : (toTetComplex _ hπ).Vertex → Fin 2 → ℂ} (hV : D.IsLift V) :
    stateSum T N μ = D.liftedSum N (branchListing T π) V (chargeResidue hL e T π N) := by
  have hfull := isFull_of_sqBracket_eq T hL e hD
  have hsq := hV.liftRoots_sq_tetRoots (N := N) hN (branchListing T π)
  have hsum := fun t => (hV.liftRoots_spec (N := N) hN hfull (branchListing T π) t).1
  have hlifted := hV.liftedSum_eq_kernelSum (N := N) hN hfull (branchListing T π)
    (fun _ _ _ _ _ _ h h' he => vertex_eq_of_listEdge_eq T hL e h h' he)
    (chargeResidue hL e T π N) _ (sum_typeCharge_chargeBetween T hL e)
    (edgePairing_chargeBetween T hL e)
  -- the roots enter as variables, so that unification does not unfold them
  generalize TetComplex.Decoration.liftRoots N (branchListing T π) V = q at hsq hsum hlifted
  exact (stateSum_eq_kernelSum T hL e hD hN hpos hsq hsum).trans hlifted.symm

/-- On the complex of a D-triangulation all charges modulo `N` give one sum up to a phase. -/
theorem phaseEq_decoratedSum_of_charge (hN : Odd N) (D : (toTetComplex _ hπ).Decoration)
    {ℓ : T.tri.Tet → Equiv.Perm (Fin 4)} (hℓ : (toTetComplex _ hπ).IsListing ℓ)
    {c c' : T.tri.Tet → Fin 4 → Fin 4 → ZMod N} (hc : (toTetComplex _ hπ).IsChargeMod N c)
    (hc' : (toTetComplex _ hπ).IsChargeMod N c') :
    PhaseEq N (D.decoratedSum N ℓ c') (D.decoratedSum N ℓ c) := by
  obtain ⟨ξ, hξ, h⟩ := TetComplex.exists_cyclicSum_eq_of_charge hN hℓ
    (hasConnectedStars_toTetComplex hπ) (exists_vertex_toTetComplex hπ)
    (card_edge_toTetComplex hπ (c := T.charge) T.isIntegralCharge) (D.edgeRoot N)
    ((toTetComplex _ hπ).tetRoots N ℓ (D.edgeRoot N)) hc hc'
  exact ⟨ξ, by rw [mul_comm, pow_mul, hξ, one_pow], h⟩

/-- On the complex of a D-triangulation all charges modulo `N` give a lift one sum up to an `N`-th
root of unity. -/
theorem rootEq_liftedSum_of_charge (hN : Odd N) (D : (toTetComplex _ hπ).Decoration)
    (V : (toTetComplex _ hπ).Vertex → Fin 2 → ℂ)
    {ℓ : T.tri.Tet → Equiv.Perm (Fin 4)} (hℓ : (toTetComplex _ hπ).IsListing ℓ)
    {c c' : T.tri.Tet → Fin 4 → Fin 4 → ZMod N} (hc : (toTetComplex _ hπ).IsChargeMod N c)
    (hc' : (toTetComplex _ hπ).IsChargeMod N c') :
    RootEq N (D.liftedSum N ℓ V c') (D.liftedSum N ℓ V c) :=
  TetComplex.exists_cyclicSum_eq_of_charge hN hℓ
    (hasConnectedStars_toTetComplex hπ) (exists_vertex_toTetComplex hπ)
    (card_edge_toTetComplex hπ (c := T.charge) T.isIntegralCharge) (D.edgeRoot N)
    (TetComplex.Decoration.liftRoots N ℓ V) hc hc'

end SpineCalculus

end
