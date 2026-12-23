/-
Tests for simplicial chains with coefficients in a local system.
-/
import Canon.Lemmas.Links2.LocalCoefficients.Simplicial
import Canon.Lemmas.Triangulation.PrismBoundary
import Canon.Lemmas.Triangulation.TwistedBoundary
import Canon.Published2.SimplicialCocycle.Sanity
import Canon.Published2.SimplicialLocalSystem

/-!
# Tests for simplicial chains with coefficients in a local system

* The matrix of the boundary in the basis of simplices.
* For the trivial local system every coordinate of a chain is an ordinary simplicial chain.
* Another choice of bases of the fibres gives an isomorphic complex.
* For a triangulated space and a representation of its fundamental group the matrices are those of
  the twisted chain complex.
* For a system of local coefficients on a triangulated space, given on paths, the matrices of the
  transports along the edges give the boundary of its simplicial chains.
* On a circle a constant section is a cycle when the monodromy fixes it.
-/

namespace Published2.SimplicialLocalSystem.Sanity

open Matrix AbstractSimplicialComplex

variable {V : Type*} [LinearOrder V] {K : AbstractSimplicialComplex V} {R : Type*} [CommRing R]
  {r : ℕ} (c : SimplicialCocycle K (GL (Fin r) R))

/-- The vectors of the basis. -/
theorem basis_apply (n : ℕ) (s : K.Simplex n) (i : Fin r) :
    basis c n (s, i) = Finsupp.single s (Pi.single i (1 : R)) := by
  refine ((Finsupp.basis fun _ : K.Simplex n => Pi.basisFun R (Fin r)).reindex_apply
    (Equiv.sigmaEquivProd _ _) (s, i)).trans ?_
  rw [Finsupp.coe_basis]
  exact congrArg _ (Pi.basisFun_apply R (Fin r) i)

/-- The coordinates of a chain. -/
theorem basis_repr_apply (n : ℕ) (x : K.Simplex n →₀ Fin r → R) (s : K.Simplex n) (i : Fin r) :
    (basis c n).repr x (s, i) = x s i :=
  rfl

open scoped Classical in
/-- The matrix of the boundary in the basis of simplices with basis vectors. -/
theorem repr_boundary_basis (n : ℕ) (s : K.Simplex n) (t : K.Simplex (n + 1)) (i j : Fin r) :
    (basis c n).repr (boundary c n (basis c (n + 1) (t, j))) (s, i) =
      ∑ m : Fin (n + 2), if t.deleteVertex m = s then
        (-1) ^ (m : ℕ) * (c (s.vertex 0) (t.vertex 0)).1 i j else 0 := by
  rw [basis_repr_apply, basis_apply, boundary_single, Finsupp.finsetSum_apply, Finset.sum_apply]
  refine Finset.sum_congr rfl fun m _ => ?_
  rw [Finsupp.smul_apply, Finsupp.single_apply]
  split_ifs with h
  · rw [h, mulVec_single_one, Pi.smul_apply, zsmul_eq_mul]
    push_cast
    rfl
  · rw [smul_zero, Pi.zero_apply]

/-- For the trivial local system every coordinate of a chain is an ordinary simplicial chain. -/
theorem mapRange_boundary_of_eq_one (hc : ∀ v w, c v w = 1) (n : ℕ) (i : Fin r) :
    Finsupp.mapRange.linearMap (LinearMap.proj i) ∘ₗ boundary c n =
      simplicialBoundaryMap K R n ∘ₗ Finsupp.mapRange.linearMap (LinearMap.proj i) := by
  refine Finsupp.lhom_ext fun s a => ?_
  rw [LinearMap.comp_apply, boundary_single, map_sum, LinearMap.comp_apply,
    Finsupp.mapRange.linearMap_apply, Finsupp.mapRange_single, simplicialBoundaryMap,
    Finsupp.linearCombination_single, Finset.smul_sum]
  refine Finset.sum_congr rfl fun m _ => ?_
  rw [map_zsmul, Finsupp.mapRange.linearMap_apply, Finsupp.mapRange_single, hc, Units.val_one,
    one_mulVec, smul_comm ((LinearMap.proj i : (Fin r → R) →ₗ[R] R) a),
    Finsupp.smul_single _ _ (1 : R), smul_eq_mul, mul_one]

/-- The differential of the chain complex is the boundary. -/
theorem d_succ (n : ℕ) : (chainComplex c).d (n + 1) n = ModuleCat.ofHom (boundary c n) :=
  ChainComplex.of_d (fun n => ModuleCat.of R (K.Simplex n →₀ Fin r → R))
    (fun n => ModuleCat.ofHom (boundary c n)) n

/-- The chain complex of the trivial local system of rank one is the simplicial chain complex. -/
theorem nonempty_iso_simplicialChainComplex {c : SimplicialCocycle K (GL (Fin 1) R)}
    (hc : ∀ v w, c v w = 1) : Nonempty (chainComplex c ≅ simplicialChainComplex K R) := by
  refine ⟨HomologicalComplex.Hom.isoOfComponents (fun n => LinearEquiv.toModuleIso
    (Finsupp.mapRange.linearEquiv (LinearEquiv.funUnique (Fin 1) R R))) fun i j h => ?_⟩
  obtain rfl : j + 1 = i := h
  have h₂ : (simplicialChainComplex K R).d (j + 1) j =
    ModuleCat.ofHom (simplicialBoundaryMap K R j) :=
      ChainComplex.of_d (fun n => ModuleCat.of R (K.Simplex n →₀ R))
        (fun n => ModuleCat.ofHom (simplicialBoundaryMap K R n)) j
  rw [d_succ, h₂]
  exact ModuleCat.hom_ext (mapRange_boundary_of_eq_one c hc j 0).symm

/-- Other bases of the fibres give an isomorphic chain complex. -/
theorem exists_linearEquiv {c c' : SimplicialCocycle K (GL (Fin r) R)} (h : V → GL (Fin r) R)
    (hc : ∀ v w, ({v, w} : Finset V) ∈ K → c' v w = h v * c v w * (h w)⁻¹) :
    ∃ φ : ∀ n, (K.Simplex n →₀ Fin r → R) ≃ₗ[R] (K.Simplex n →₀ Fin r → R),
      ∀ n x, φ n (boundary c n x) = boundary c' n (φ (n + 1) x) := by
  let ψ : (V → GL (Fin r) R) → ∀ n, (K.Simplex n →₀ Fin r → R) →ₗ[R] K.Simplex n →₀ Fin r → R :=
    fun g n => Finsupp.lsum R fun s => Finsupp.lsingle s ∘ₗ (g (s.vertex 0)).1.mulVecLin
  have hψ : ∀ g n s a, ψ g n (Finsupp.single s a) =
      Finsupp.single s ((g (s.vertex 0)).1 *ᵥ a) := fun g n s a => Finsupp.lsum_single ..
  have hinv : ∀ g n, ψ g n ∘ₗ ψ g⁻¹ n = .id := fun g n => Finsupp.lhom_ext fun s a => by
    rw [LinearMap.comp_apply, hψ, hψ, mulVec_mulVec, ← Units.val_mul, Pi.inv_apply, mul_inv_cancel,
      Units.val_one, one_mulVec, LinearMap.id_apply]
  refine ⟨fun n => .ofLinearMap (ψ h n) (ψ h⁻¹ n) (hinv h n) (by simpa using hinv h⁻¹ n),
    fun n => LinearMap.congr_fun (f := ψ h n ∘ₗ boundary c n) (g := boundary c' n ∘ₗ ψ h (n + 1))
      (Finsupp.lhom_ext fun s a => ?_)⟩
  rw [LinearMap.comp_apply, LinearMap.comp_apply, hψ, boundary_single, boundary_single, map_sum]
  refine Finset.sum_congr rfl fun m _ => ?_
  rw [map_zsmul, hψ, mulVec_mulVec, mulVec_mulVec, ← Units.val_mul, ← Units.val_mul, hc _ _ ?_,
    inv_mul_cancel_right]
  exact (K.isRelLowerSet_faces s.mem).2 (Finset.insert_subset
    (Finset.mem_of_mem_erase ((s.deleteVertex m).vertex_mem 0))
    (Finset.singleton_subset_iff.2 (s.vertex_mem 0))) (Finset.insert_nonempty _ _)

/-- The boundary of an edge. -/
theorem boundary_edge {v w : V} (h : {v, w} ∈ K) (hvw : v < w) (a : Fin r → R) :
    boundary c 0 (Finsupp.single ⟨{v, w}, h, Finset.card_pair hvw.ne⟩ a) =
      Finsupp.single ⟨{w}, K.singleton_mem w, Finset.card_singleton w⟩ ((c w v).1 *ᵥ a) -
        Finsupp.single ⟨{v}, K.singleton_mem v, Finset.card_singleton v⟩ a := by
  have hv : (⟨{v, w}, h, Finset.card_pair hvw.ne⟩ : K.Simplex 1).vertex 0 = v :=
    Finset.orderEmbOfFin_eq_of_strictMono _ (f := ![v, w]) (by simp [Fin.forall_fin_two])
      (by simp [Fin.strictMono_iff_lt_succ, Fin.forall_fin_one, hvw]) 0
  have h0 : (⟨{v, w}, h, Finset.card_pair hvw.ne⟩ : K.Simplex 1).deleteVertex 0 =
      ⟨{w}, K.singleton_mem w, Finset.card_singleton w⟩ :=
    Simplex.ext (Finset.erase_orderEmbOfFin_pair_zero rfl hvw _)
  have h1 : (⟨{v, w}, h, Finset.card_pair hvw.ne⟩ : K.Simplex 1).deleteVertex 1 =
      ⟨{v}, K.singleton_mem v, Finset.card_singleton v⟩ :=
    Simplex.ext (Finset.erase_orderEmbOfFin_pair_one rfl hvw _)
  have hs : ∀ u : V,
      (⟨{u}, K.singleton_mem u, Finset.card_singleton u⟩ : K.Simplex 0).vertex 0 = u :=
    fun u => Finset.mem_singleton.1
      (Simplex.vertex_mem ⟨{u}, K.singleton_mem u, Finset.card_singleton u⟩ 0)
  rw [boundary_single, Fin.sum_univ_two, h0, h1, hs, hs, hv, c.map_self, Units.val_one, one_mulVec]
  simp [sub_eq_add_neg]

/-- The differential of the chain complex on an edge. -/
theorem d_edge {v w : V} (h : {v, w} ∈ K) (hvw : v < w) (a : Fin r → R) :
    ((chainComplex c).d 1 0).hom (Finsupp.single ⟨{v, w}, h, Finset.card_pair hvw.ne⟩ a) =
      Finsupp.single (⟨{w}, K.singleton_mem w, Finset.card_singleton w⟩ : K.Simplex 0)
        ((c w v).1 *ᵥ a) -
          Finsupp.single (⟨{v}, K.singleton_mem v, Finset.card_singleton v⟩ : K.Simplex 0) a := by
  rw [d_succ]
  exact boundary_edge c h hvw a

/-- **A circle.** A vector that is carried around a triangle gives a cycle exactly when the
monodromy fixes it. -/
theorem boundary_circle {u v w : V} (huv : {u, v} ∈ K) (hvw : {v, w} ∈ K) (huw : {u, w} ∈ K)
    (h₁ : u < v) (h₂ : v < w) (a : Fin r → R) :
    boundary c 0 (Finsupp.single ⟨{u, v}, huv, Finset.card_pair h₁.ne⟩ a +
      Finsupp.single ⟨{v, w}, hvw, Finset.card_pair h₂.ne⟩ ((c v u).1 *ᵥ a) -
        Finsupp.single ⟨{u, w}, huw, Finset.card_pair (h₁.trans h₂).ne⟩ a) = 0 ↔
      (c u w * c w v * c v u).1 *ᵥ a = a := by
  have hwu : c w u = (c u w)⁻¹ := c.map_swap u w
  have hsum : boundary c 0 (Finsupp.single ⟨{u, v}, huv, Finset.card_pair h₁.ne⟩ a +
      Finsupp.single ⟨{v, w}, hvw, Finset.card_pair h₂.ne⟩ ((c v u).1 *ᵥ a) -
        Finsupp.single ⟨{u, w}, huw, Finset.card_pair (h₁.trans h₂).ne⟩ a) =
      Finsupp.single ⟨{w}, K.singleton_mem w, Finset.card_singleton w⟩
        ((c w v).1 *ᵥ (c v u).1 *ᵥ a - (c w u).1 *ᵥ a) := by
    rw [map_sub, map_add, boundary_edge c huv h₁, boundary_edge c hvw h₂,
      boundary_edge c huw (h₁.trans h₂), Finsupp.single_sub]
    abel
  rw [hsum, Finsupp.single_eq_zero, sub_eq_zero, mul_assoc, Units.val_mul, ← mulVec_mulVec,
    Units.val_mul, ← mulVec_mulVec, hwu]
  constructor
  · intro h
    rw [h, mulVec_mulVec, ← Units.val_mul, mul_inv_cancel, Units.val_one, one_mulVec]
  · intro h
    conv_rhs => rw [← h]
    rw [mulVec_mulVec _ (c u w)⁻¹.1, ← Units.val_mul, inv_mul_cancel, Units.val_one, one_mulVec]

/-- **A triangulated space.** A representation of the fundamental group gives a local system, and
the matrix of the boundary is that of the twisted chain complex. -/
theorem exists_eq_twistedBoundary {X F : Type*} [TopologicalSpace X] {x₀ : X} [Field F]
    (T : TriangulationB X) (ρ : FundamentalGroup X x₀ →* GL (Fin r) F)
    (γ : ∀ x, Path.Homotopic.Quotient x₀ x) :
    ∃ c : SimplicialCocycle T.complex (GL (Fin r) F), (∀ v w, c w v = ρ (T.edgeLoop γ v w)) ∧
      ∀ (n : ℕ) (s : T.Simplex n) (t : T.Simplex (n + 1)) (i j : Fin r),
        T.twistedBoundary ρ γ n (s, i) (t, j) =
          boundary c n (Finsupp.single ⟨t.1, t.2.1, t.2.2⟩ (Pi.single j 1))
            ⟨s.1, s.2.1, s.2.2⟩ i := by
  have hnot : ∀ v w, ({v, w} : Finset (Fin T.numVertices)) ∉ T.complex.faces →
      T.edgeLoop γ v w = 1 := fun v w h => by
    unfold TriangulationB.edgeLoop
    rw [dif_neg h]
  let c : SimplicialCocycle T.complex (GL (Fin r) F) :=
    { toFun := fun w v => ρ (T.edgeLoop γ v w)
      map_self := fun v => by rw [T.edgeLoop_self, map_one]
      map_swap := fun w v => by
        by_cases h : ({v, w} : Finset (Fin T.numVertices)) ∈ T.complex.faces
        · rw [← map_inv, T.edgeLoop_inv γ h]
        · rw [hnot v w h, hnot w v (Finset.pair_comm v w ▸ h), map_one, inv_one]
      map_of_notMem := fun w v h => by rw [hnot v w (Finset.pair_comm w v ▸ h), map_one]
      isFlat := fun i j k h => by
        change ρ (T.edgeLoop γ j i) * ρ (T.edgeLoop γ k j) * ρ (T.edgeLoop γ i k) = 1
        rw [← map_mul, ← map_mul, T.edgeLoop_mul γ h (by simp) (by simp) (by simp),
          T.edgeLoop_mul γ h (by simp) (by simp) (by simp), T.edgeLoop_self, map_one] }
  refine ⟨c, fun _ _ => rfl, fun n s t i j => ?_⟩
  have hsum : ∀ f : Fin T.numVertices → F, ∑ v ∈ t.1, f v = ∑ m, f (t.1.orderEmbOfFin t.2.2 m) :=
    fun f => by
      conv_lhs => rw [← Finset.map_orderEmbOfFin_univ t.1 t.2.2, Finset.sum_map]
      rfl
  rw [boundary_single, Finsupp.finsetSum_apply, Finset.sum_apply, TriangulationB.twistedBoundary]
  dsimp only
  rw [hsum]
  refine Finset.sum_congr rfl fun m _ => ?_
  rw [Finset.card_filter_lt_orderEmbOfFin, Finsupp.smul_apply]
  split_ifs with h
  · have h' : (⟨t.1, t.2.1, t.2.2⟩ : T.complex.Simplex (n + 1)).deleteVertex m =
      ⟨s.1, s.2.1, s.2.2⟩ := Simplex.ext h
    rw [h', Finsupp.single_eq_same, mulVec_single_one, Pi.smul_apply, zsmul_eq_mul]
    push_cast
    rfl
  · rw [Finsupp.single_eq_of_ne fun h' => h (congrArg Simplex.vertices h').symm, smul_zero,
      Pi.zero_apply]

open CategoryTheory LocalCoefficients in
/-- **A system of local coefficients** on a triangulated space, with a basis of the fibre over each
vertex, gives a cocycle, the matrices of the transports along the edges, and the boundary is that of
simplicial chains with local coefficients. -/
theorem exists_eq_simplicialBoundary {X R : Type*} [TopologicalSpace X] [CommRing R]
    (T : TriangulationB X) (L : LocalSystem R X)
    (b : ∀ v, (Fin r → R) ≃ₗ[R] L.obj ⟨T.vertex v⟩) :
    ∃ c : SimplicialCocycle T.complex (GL (Fin r) R),
      (∀ v w (h : {v, w} ∈ T.complex.faces) a, b w ((c w v).1 *ᵥ a) =
        L.map (FundamentalGroupoid.fromPath (.mk (T.edgePath h))) (b v a)) ∧
      ∀ (n : ℕ) (s : T.Simplex (n + 1)) (t : T.Simplex n) (a : Fin r → R),
        simplicialBoundary L T n (DFinsupp.single s (b (s.vertex 0) a)) t =
          b (t.vertex 0) (boundary c n (Finsupp.single ⟨s.1, s.2.1, s.2.2⟩ a)
            ⟨t.1, t.2.1, t.2.2⟩) := by
  classical
  let p v w (h : {v, w} ∈ T.complex.faces) :=
    L.map (FundamentalGroupoid.fromPath (.mk (T.edgePath h)))
  let g v w (h : {v, w} ∈ T.complex.faces) : GL (Fin r) R := GeneralLinearGroup.toLin.symm
    (.ofLinearEquiv (b v ≪≫ₗ (asIso (p v w h)).toLinearEquiv ≪≫ₗ (b w).symm))
  have hg v w h a : b w ((g v w h).1 *ᵥ a) = p v w h (b v a) := by
    have := LinearMap.congr_fun (congrArg Units.val (GeneralLinearGroup.toLin.apply_symm_apply
      (.ofLinearEquiv (b v ≪≫ₗ (asIso (p v w h)).toLinearEquiv ≪≫ₗ (b w).symm)))) a
    exact (congrArg (b w) this).trans ((b w).apply_symm_apply _)
  have hp {u v w} (h₁ h₂ h₃) {s : Finset (Fin T.numVertices)} (hs : s ∈ T.complex.faces)
      (hu : u ∈ s) (hv : v ∈ s) (hw : w ∈ s) : p u v h₁ ≫ p v w h₂ = p u w h₃ :=
    (L.map_comp _ _).symm.trans (congrArg (fun q => L.map (FundamentalGroupoid.fromPath q))
      (Path.Homotopic.Quotient.eq.2 (T.edgePath_trans_homotopic h₁ h₂ h₃ hs hu hv hw)))
  have hgg {u v w} (h₁ h₂ h₃) {s : Finset (Fin T.numVertices)} (hs : s ∈ T.complex.faces)
      (hu : u ∈ s) (hv : v ∈ s) (hw : w ∈ s) : g v w h₂ * g u v h₁ = g u w h₃ := by
    refine Units.ext (mulVec_injective (funext fun a => (b w).injective ?_))
    rw [Units.val_mul, ← mulVec_mulVec, hg, hg, hg]
    exact ConcreteCategory.congr_hom (hp h₁ h₂ h₃ hs hu hv hw) (b u a)
  have hself v h : g v v h = 1 :=
    mul_left_cancel ((hgg h h h h (by simp) (by simp) (by simp)).trans (mul_one _).symm)
  let c : SimplicialCocycle T.complex (GL (Fin r) R) :=
    { toFun := fun w v => if h : {v, w} ∈ T.complex.faces then g v w h else 1
      map_self := fun v => by
        split_ifs with h
        · exact hself v h
        · rfl
      map_swap := fun w v => by
        by_cases h : {v, w} ∈ T.complex.faces
        · have h' : {w, v} ∈ T.complex.faces := Finset.pair_comm v w ▸ h
          rw [dif_pos h, dif_pos h', eq_inv_iff_mul_eq_one,
            hgg h h' (by simpa using T.complex.singleton_mem v) h (by simp) (by simp) (by simp),
            hself]
        · rw [dif_neg h, dif_neg (Finset.pair_comm v w ▸ h), inv_one]
      map_of_notMem := fun w v h => dif_neg (Finset.pair_comm w v ▸ h)
      isFlat := fun u v w h => by
        have hu : u ∈ ({u, v, w} : Finset (Fin T.numVertices)) := by simp
        have hv : v ∈ ({u, v, w} : Finset (Fin T.numVertices)) := by simp
        have hw : w ∈ ({u, v, w} : Finset (Fin T.numVertices)) := by simp
        have hs {x y} := T.pair_mem_faces h (a := x) (b := y)
        refine (congrArg₂ (· * ·) (congrArg₂ (· * ·) (dif_pos (hs hv hu)) (dif_pos (hs hw hv)))
          (dif_pos (hs hu hw))).trans ?_
        rw [hgg (hs hw hv) (hs hv hu) (hs hw hu) h hw hv hu,
          hgg (hs hu hw) (hs hw hu) (hs hu hu) h hu hw hu, hself] }
  have hc v w (h : {v, w} ∈ T.complex.faces) a : b w ((c w v).1 *ᵥ a) = p v w h (b v a) :=
    (congrArg (fun x : GL (Fin r) R => b w (x.1 *ᵥ a)) (dif_pos h)).trans (hg v w h a)
  refine ⟨c, hc, fun n s t a => ?_⟩
  rw [simplicialBoundary_single, boundary_single, DFinsupp.finsetSum_apply,
    Finsupp.finsetSum_apply, map_sum]
  refine Finset.sum_congr rfl fun i _ => ?_
  rw [DFinsupp.smul_apply, Finsupp.smul_apply, map_zsmul]
  refine congrArg _ ?_
  by_cases h : s.face i = t
  · subst h
    refine DFinsupp.single_eq_same.trans ((hc _ _ (first_pair_mem_faces s i) a).symm.trans ?_)
    exact congrArg _ Finsupp.single_eq_same.symm
  · refine (DFinsupp.single_eq_of_ne (Ne.symm h)).trans ((map_zero (b _)).symm.trans ?_)
    exact congrArg _ (Finsupp.single_eq_of_ne fun h' =>
      h (Subtype.ext (congrArg Simplex.vertices h').symm)).symm

end Published2.SimplicialLocalSystem.Sanity
