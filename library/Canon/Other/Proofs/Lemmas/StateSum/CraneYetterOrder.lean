import Canon.Other.Proofs.Lemmas.Manifold.OrderSwap
import Canon.Other.Proofs.Lemmas.StateSum.DualLabel
import Canon.Other.Proofs.Lemmas.StateSum.FifteenJSymmetry
import Canon.Other.Proofs.Lemmas.StateSum.TenJBases
import Canon.Other.Proofs.Lemmas.StateSum.TetrahedronMoves
import Canon.Other.Proofs.QuantumInvariant.StateSum.FusionCategory

/-!
# The state sum of Crane, Yetter and Kauffman does not depend on the order of the vertices

Exchanging two vertices that are adjacent in the order dualises the labels of the triangles
through both and turns the maps of the tetrahedra through both, which preserves every network
and every trace pairing. Any two orders are joined by such exchanges.
-/

open CategoryTheory MonoidalCategory Module

namespace Canon

universe w v u t i

namespace OrderedSimplicialComplex.Simplex

variable {V : Type t} [DecidableEq V] {K : OrderedSimplicialComplex V} {n : ℕ}

/-- The vertices of a triangle of a simplex. -/
theorem vertices_triangle (s : K.Simplex n) (i j l : Fin (n + 1)) (h : i < j ∧ j < l) :
    (s.triangle i j l h).vertices = ({i, j, l} : Finset (Fin (n + 1))).image s.1 := by
  ext x
  simp [vertices, triangle, Fin.exists_fin_succ, eq_comm]

end OrderedSimplicialComplex.Simplex

namespace StateSum

open OrientedCombinatorialFourManifold OrderedSimplicialComplex TraceDualPair

variable {k : Type w} [Field k] {C : Type u} [Category.{v} C] [Preadditive C] [Linear k C]
  [MonoidalCategory C] [MonoidalPreadditive C] [MonoidalLinear k C] [RightRigidCategory C]
  [BraidedCategory C] [RibbonCategory C] [IsFiniteSemisimpleSpherical k C] {ι : Type i}
  {J : ι → C} {V : Type t} [DecidableEq V] [Fintype V] {M : OrientedCombinatorialFourManifold V}
  {x y : V}

section Labels

variable (hxy : M.IsAdjacent x y) (dual : ι → ι) (f : M.Simplex 2 → ι)

/-- The labels in the order with `x` and `y` exchanged: those of the triangles through both are
dualised. -/
noncomputable def swappedLabels (σ : (M.swap hxy).Simplex 2) : ι :=
  if x ∈ σ.vertices ∧ y ∈ σ.vertices then dual (f (M.swapEquiv x y 2 σ))
  else f (M.swapEquiv x y 2 σ)

variable {n : ℕ} {s : M.Simplex n} {s' : (M.swap hxy).Simplex n}

/-- The label of a triangle of a simplex through both exchanged vertices. -/
theorem swappedLabels_triangle (hv : s'.vertices = s.vertices) {c : Fin n}
    (hu : s.1 c.castSucc = x) (hw : s.1 c.succ = y) (i j l : Fin (n + 1)) (h : i < j ∧ j < l)
    (i' j' l' : Fin (n + 1)) (h' : i' < j' ∧ j' < l')
    (hS : ({i, j, l} : Finset _).image (Equiv.swap c.castSucc c.succ) = {i', j', l'}) :
    swappedLabels hxy dual f (s'.triangle i j l h) =
      if c.castSucc ∈ ({i', j', l'} : Finset _) ∧ c.succ ∈ ({i', j', l'} : Finset _) then
        dual (f (s.triangle i' j' l' h'))
      else f (s.triangle i' j' l' h') := by
  have hvt : (s'.triangle i j l h).vertices = (s.triangle i' j' l' h').vertices := by
    rw [Simplex.vertices_triangle, Simplex.vertices_triangle, ← hS, Finset.image_image]
    exact Finset.image_congr fun a _ => swapComplex_simplex_apply_mem hv hu hw a
  have he : M.swapEquiv x y 2 (s'.triangle i j l h) = s.triangle i' j' l' h' :=
    Simplex.eq_of_vertices_eq ((vertices_swapEquiv M x y _).trans hvt)
  rw [swappedLabels, he, hvt, Simplex.vertices_triangle, ← hu, ← hw]
  simp only [s.injective.mem_finset_image]

/-- The label of a triangle through both exchanged vertices is dualised. -/
theorem swappedLabels_triangle_dual (hv : s'.vertices = s.vertices) {c : Fin n}
    (hu : s.1 c.castSucc = x) (hw : s.1 c.succ = y) (i j l : Fin (n + 1)) (h : i < j ∧ j < l)
    (i' j' l' : Fin (n + 1)) (h' : i' < j' ∧ j' < l')
    (hS : ({i, j, l} : Finset _).image (Equiv.swap c.castSucc c.succ) = {i', j', l'})
    (hc : c.castSucc ∈ ({i', j', l'} : Finset _) ∧ c.succ ∈ ({i', j', l'} : Finset _)) :
    swappedLabels hxy dual f (s'.triangle i j l h) = dual (f (s.triangle i' j' l' h')) :=
  (swappedLabels_triangle hxy dual f hv hu hw i j l h i' j' l' h' hS).trans (if_pos hc)

/-- The label of a triangle missing one of the exchanged vertices is kept. -/
theorem swappedLabels_triangle_same (hv : s'.vertices = s.vertices) {c : Fin n}
    (hu : s.1 c.castSucc = x) (hw : s.1 c.succ = y) (i j l : Fin (n + 1)) (h : i < j ∧ j < l)
    (i' j' l' : Fin (n + 1)) (h' : i' < j' ∧ j' < l')
    (hS : ({i, j, l} : Finset _).image (Equiv.swap c.castSucc c.succ) = {i', j', l'})
    (hc : ¬ (c.castSucc ∈ ({i', j', l'} : Finset _) ∧ c.succ ∈ ({i', j', l'} : Finset _))) :
    swappedLabels hxy dual f (s'.triangle i j l h) = f (s.triangle i' j' l' h') :=
  (swappedLabels_triangle hxy dual f hv hu hw i j l h i' j' l' h' hS).trans (if_neg hc)

/-- The labels of a simplex missing one of the exchanged vertices are kept. -/
theorem swappedLabels_triangle_notMem (hv : s'.vertices = s.vertices)
    (hn : ¬ (x ∈ s.vertices ∧ y ∈ s.vertices)) (i j l : Fin (n + 1)) (h : i < j ∧ j < l) :
    swappedLabels hxy dual f (s'.triangle i j l h) = f (s.triangle i j l h) := by
  have hvt : (s'.triangle i j l h).vertices = (s.triangle i j l h).vertices := by
    rw [Simplex.vertices_triangle, Simplex.vertices_triangle]
    exact Finset.image_congr fun a _ => swapComplex_simplex_apply_notMem hxy hv hn a
  have he : M.swapEquiv x y 2 (s'.triangle i j l h) = s.triangle i j l h :=
    Simplex.eq_of_vertices_eq ((vertices_swapEquiv M x y _).trans hvt)
  rw [swappedLabels, he, hvt, if_neg]
  rw [Simplex.vertices_triangle]
  exact fun e => hn ⟨Finset.image_subset_image (Finset.subset_univ _) e.1,
    Finset.image_subset_image (Finset.subset_univ _) e.2⟩

end Labels

section Turned

variable (x y) in
/-- The maps `a'`, `b'` of a tetrahedron in the exchanged order correspond to the maps `a`, `b` of
the tetrahedron in the order: kept if it misses an exchanged vertex, and turned by their
positions otherwise. -/
def IsTurned {dual : ι → ι} (P : ∀ a, TraceDualPair (J a) (J (dual a)))
    {M' : OrientedCombinatorialFourManifold V} {f : M.Simplex 2 → ι} {g : M'.Simplex 2 → ι}
    (τ : M.Simplex 3) (τ' : M'.Simplex 3) (a : UpSpace J f τ) (b : DownSpace J f τ)
    (a' : UpSpace J g τ') (b' : DownSpace J g τ') : Prop :=
  (¬ (x ∈ τ.vertices ∧ y ∈ τ.vertices) → HEq a' a ∧ HEq b' b) ∧
  (τ.1 0 = x ∧ τ.1 1 = y →
    HEq a' (crossRight (P (f (τ.triangle 0 1 3 (by decide))))
        (P (f (τ.triangle 0 1 2 (by decide)))) b) ∧
      HEq b' (crossRight' (P (f (τ.triangle 0 1 2 (by decide))))
        (P (f (τ.triangle 0 1 3 (by decide)))) a)) ∧
  (τ.1 1 = x ∧ τ.1 2 = y →
    HEq a' (unrotate (P (f (τ.triangle 0 1 2 (by decide)))).symm
        (P (f (τ.triangle 1 2 3 (by decide)))).symm b) ∧
      HEq b' (rotate (P (f (τ.triangle 0 1 2 (by decide))))
        (P (f (τ.triangle 1 2 3 (by decide)))) a)) ∧
  (τ.1 2 = x ∧ τ.1 3 = y →
    HEq a' (crossLeft' (P (f (τ.triangle 1 2 3 (by decide))))
        (P (f (τ.triangle 0 2 3 (by decide)))) b) ∧
      HEq b' (crossLeft (P (f (τ.triangle 0 2 3 (by decide))))
        (P (f (τ.triangle 1 2 3 (by decide)))) a))

variable (hxy : M.IsAdjacent x y) {dual : ι → ι} (P : ∀ a, TraceDualPair (J a) (J (dual a)))
  (f : M.Simplex 2 → ι)

/-- Every basis of the maps of a tetrahedron is turned into one in the exchanged order. -/
theorem exists_turned_basis (τ : M.Simplex 3) (τ' : (M.swap hxy).Simplex 3)
    (hv : τ'.vertices = τ.vertices) {κ : Type*} [Fintype κ] [DecidableEq κ]
    (b : Basis κ k (UpSpace J f τ)) :
    ∃ b' : Basis κ k (UpSpace J (swappedLabels hxy dual f) τ'), ∀ j,
      IsTurned x y P τ τ' (b j)
        (pairingDualBasis (homTracePairing k _ _) (homTracePairing_flip_bijective k _ _) b j)
        (b' j)
        (pairingDualBasis (homTracePairing k _ _) (homTracePairing_flip_bijective k _ _) b' j) := by
  have ne : ∀ {p q : Fin 4} {z : V}, p ≠ q → τ.1 p = z → τ.1 q ≠ z :=
    fun hpq hp hq => hpq (τ.injective (hp.trans hq.symm))
  have mem : ∀ {p : Fin 4} {z : V}, τ.1 p = z → z ∈ τ.vertices :=
    fun hp => hp ▸ Finset.mem_image_of_mem _ (Finset.mem_univ _)
  by_cases hb : x ∈ τ.vertices ∧ y ∈ τ.vertices
  · obtain ⟨c, hu, hw⟩ := hxy.exists_position τ hb.1 hb.2
    have D := swappedLabels_triangle_dual hxy dual f hv hu hw
    have S := swappedLabels_triangle_same hxy dual f hv hu hw
    fin_cases c
    · obtain ⟨b', hb'⟩ := exists_moved_basis
        (congrArg₂ (fun p q => J p ⊗ J q)
          (S 0 2 3 (by decide) 1 2 3 (by decide) (by decide) (by decide))
          (D 0 1 2 (by decide) 0 1 2 (by decide) (by decide) (by decide)))
        (congrArg₂ (fun p q => J p ⊗ J q)
          (S 1 2 3 (by decide) 0 2 3 (by decide) (by decide) (by decide))
          (D 0 1 3 (by decide) 0 1 3 (by decide) (by decide) (by decide)))
        b (crossRightLinearEquiv k (P _) (P _)) (crossRightLinearEquiv k (P _).symm (P _).symm).symm
        fun F G => by
          rw [catTrace_comp_comm]
          exact (catTrace_crossRight_comp _ _ _ _).symm.trans
            (by congr 2; exact crossRight_crossRight' _ _ _)
      refine ⟨b', fun j => ⟨fun hn => absurd hb hn, fun _ => hb' j, fun e => ?_, fun e => ?_⟩⟩
      · exact absurd e.1 (ne (by decide) hu)
      · exact absurd e.1 (ne (by decide) hu)
    · obtain ⟨b', hb'⟩ := exists_moved_basis
        (congrArg₂ (fun p q => J p ⊗ J q)
          (S 0 2 3 (by decide) 0 1 3 (by decide) (by decide) (by decide))
          (D 0 1 2 (by decide) 0 1 2 (by decide) (by decide) (by decide)))
        (congrArg₂ (fun p q => J p ⊗ J q)
          (D 1 2 3 (by decide) 1 2 3 (by decide) (by decide) (by decide))
          (S 0 1 3 (by decide) 0 2 3 (by decide) (by decide) (by decide)))
        b (rotateLinearEquiv k (P _).symm (P _).symm).symm (rotateLinearEquiv k (P _) (P _))
        fun F G => by
          rw [catTrace_comp_comm]
          exact (catTrace_rotate_symm_comp (P _).symm (P _).symm _ _).trans
            (by congr 2; exact rotate_unrotate _ _ _)
      refine ⟨b', fun j => ⟨fun hn => absurd hb hn, fun e => ?_, fun _ => hb' j, fun e => ?_⟩⟩
      · exact absurd e.1 (ne (by decide) hu)
      · exact absurd e.1 (ne (by decide) hu)
    · obtain ⟨b', hb'⟩ := exists_moved_basis
        (congrArg₂ (fun p q => J p ⊗ J q)
          (D 0 2 3 (by decide) 0 2 3 (by decide) (by decide) (by decide))
          (S 0 1 2 (by decide) 0 1 3 (by decide) (by decide) (by decide)))
        (congrArg₂ (fun p q => J p ⊗ J q)
          (D 1 2 3 (by decide) 1 2 3 (by decide) (by decide) (by decide))
          (S 0 1 3 (by decide) 0 1 2 (by decide) (by decide) (by decide)))
        b (crossLeftLinearEquiv k (P _).symm (P _).symm).symm (crossLeftLinearEquiv k (P _) (P _))
        fun F G => by
          rw [catTrace_comp_comm G F]
          exact (catTrace_crossLeft_comp _ _ _ _).symm.trans
            (by congr 2; exact crossLeft_crossLeft' _ _ _)
      refine ⟨b', fun j => ⟨fun hn => absurd hb hn, fun e => ?_, fun e => ?_, fun _ => hb' j⟩⟩
      · exact absurd e.1 (ne (by decide) hu)
      · exact absurd e.1 (ne (by decide) hu)
  · have S := swappedLabels_triangle_notMem hxy dual f hv hb
    obtain ⟨b', hb'⟩ := exists_same_basis
      (congrArg₂ (fun p q => J p ⊗ J q) (S 0 2 3 (by decide)) (S 0 1 2 (by decide)))
      (congrArg₂ (fun p q => J p ⊗ J q) (S 1 2 3 (by decide)) (S 0 1 3 (by decide))) b
    exact ⟨b', fun j => ⟨fun _ => hb' j, fun e => absurd ⟨mem e.1, mem e.2⟩ hb,
      fun e => absurd ⟨mem e.1, mem e.2⟩ hb, fun e => absurd ⟨mem e.1, mem e.2⟩ hb⟩⟩

variable {U : ∀ τ, UpSpace J f τ} {D : ∀ τ, DownSpace J f τ}
  {U' : ∀ τ, UpSpace J (swappedLabels hxy dual f) τ}
  {D' : ∀ τ, DownSpace J (swappedLabels hxy dual f) τ}

/-- Turned maps give the same network to each 4-simplex. -/
theorem networkValue_swap
    (H : ∀ τ τ', τ'.vertices = τ.vertices → IsTurned x y P τ τ' (U τ) (D τ) (U' τ') (D' τ'))
    (ξ : M.Simplex 4) (ξ' : (M.swap hxy).Simplex 4) (hv : ξ'.vertices = ξ.vertices) :
    networkValue k J (swappedLabels hxy dual f) U' D' ξ' = networkValue k J f U D ξ := by
  have he : M.swapEquiv x y 4 ξ' = ξ :=
    Simplex.eq_of_vertices_eq ((vertices_swapEquiv M x y ξ').trans hv)
  unfold networkValue
  by_cases hb : x ∈ ξ.vertices ∧ y ∈ ξ.vertices
  · obtain ⟨c, hu, hw⟩ := hxy.exists_position ξ hb.1 hb.2
    have hsign : (M.swap hxy).sign ξ' = -M.sign ξ := by
      change M.swapSign x y ξ' = _
      unfold swapSign
      erw [hv, if_pos hb, he]
    have hf : ∀ i i', Equiv.swap c.castSucc c.succ i = i' →
        (ξ'.face i).vertices = (ξ.face i').vertices := fun i i' hi => by
      rw [Simplex.vertices_face, Simplex.vertices_face, hv,
        swapComplex_simplex_apply_mem hv hu hw i, hi]
    have hn : ∀ i', i' = c.castSucc ∨ i' = c.succ →
        ¬ (x ∈ (ξ.face i').vertices ∧ y ∈ (ξ.face i').vertices) := fun i' hi => by
      rw [Simplex.vertices_face]
      rcases hi with rfl | rfl <;> simp [hu, hw]
    have F := fun i i' hi => H (ξ.face i') (ξ'.face i) (hf i i' hi)
    have K : ∀ i i' hi hi', _ := fun i i' hi hi' => (F i i' hi).1 (hn i' hi')
    have A := swappedLabels_triangle_dual hxy dual f hv hu hw
    have S := swappedLabels_triangle_same hxy dual f hv hu hw
    fin_cases c
    · have l012 := A 0 1 2 (by decide) 0 1 2 (by decide) (by decide) (by decide)
      have l013 := A 0 1 3 (by decide) 0 1 3 (by decide) (by decide) (by decide)
      have l014 := A 0 1 4 (by decide) 0 1 4 (by decide) (by decide) (by decide)
      have l023 := S 0 2 3 (by decide) 1 2 3 (by decide) (by decide) (by decide)
      have l024 := S 0 2 4 (by decide) 1 2 4 (by decide) (by decide) (by decide)
      have l034 := S 0 3 4 (by decide) 1 3 4 (by decide) (by decide) (by decide)
      have l123 := S 1 2 3 (by decide) 0 2 3 (by decide) (by decide) (by decide)
      have l124 := S 1 2 4 (by decide) 0 2 4 (by decide) (by decide) (by decide)
      have l134 := S 1 3 4 (by decide) 0 3 4 (by decide) (by decide) (by decide)
      have l234 := S 2 3 4 (by decide) 2 3 4 (by decide) (by decide) (by decide)
      have k0 := K 0 1 (by decide) (by decide)
      have k1 := K 1 0 (by decide) (by decide)
      have t2 := (F 2 2 (by decide)).2.1 ⟨hu, hw⟩
      have t3 := (F 3 3 (by decide)).2.1 ⟨hu, hw⟩
      have t4 := (F 4 4 (by decide)).2.1 ⟨hu, hw⟩
      rcases Int.units_eq_one_or (M.sign ξ) with e | e
      · rw [if_neg (by rw [hsign, e]; decide), if_pos e]
        exact (fifteenJNeg_heq l012 l013 l014 l023 l024 l034 l123 l124 l134 l234
          k1.1 t3.1 k0.2 t2.2 t4.2).trans (fifteenJPos_swap01 _ _ _ _ _ _ _ _).symm
      · rw [if_pos (by rw [hsign, e]; decide), if_neg (by rw [e]; decide)]
        exact (fifteenJPos_heq l012 l013 l014 l023 l024 l034 l123 l124 l134 l234
          t4.1 t2.1 k0.1 t3.2 k1.2).trans (fifteenJNeg_swap01 _ _ _ _ _ _ _ _).symm
    · have l012 := A 0 1 2 (by decide) 0 1 2 (by decide) (by decide) (by decide)
      have l013 := S 0 1 3 (by decide) 0 2 3 (by decide) (by decide) (by decide)
      have l014 := S 0 1 4 (by decide) 0 2 4 (by decide) (by decide) (by decide)
      have l023 := S 0 2 3 (by decide) 0 1 3 (by decide) (by decide) (by decide)
      have l024 := S 0 2 4 (by decide) 0 1 4 (by decide) (by decide) (by decide)
      have l034 := S 0 3 4 (by decide) 0 3 4 (by decide) (by decide) (by decide)
      have l123 := A 1 2 3 (by decide) 1 2 3 (by decide) (by decide) (by decide)
      have l124 := A 1 2 4 (by decide) 1 2 4 (by decide) (by decide) (by decide)
      have l134 := S 1 3 4 (by decide) 2 3 4 (by decide) (by decide) (by decide)
      have l234 := S 2 3 4 (by decide) 1 3 4 (by decide) (by decide) (by decide)
      have t0 := (F 0 0 (by decide)).2.1 ⟨hu, hw⟩
      have k1 := K 1 2 (by decide) (by decide)
      have k2 := K 2 1 (by decide) (by decide)
      have t3 := (F 3 3 (by decide)).2.2.1 ⟨hu, hw⟩
      have t4 := (F 4 4 (by decide)).2.2.1 ⟨hu, hw⟩
      rcases Int.units_eq_one_or (M.sign ξ) with e | e
      · rw [if_neg (by rw [hsign, e]; decide), if_pos e]
        exact (fifteenJNeg_heq l012 l013 l014 l023 l024 l034 l123 l124 l134 l234
          k1.1 t3.1 t0.2 k2.2 t4.2).trans (fifteenJPos_swap12 _ _ _ _ _ _ _ _).symm
      · rw [if_pos (by rw [hsign, e]; decide), if_neg (by rw [e]; decide)]
        exact (fifteenJPos_heq l012 l013 l014 l023 l024 l034 l123 l124 l134 l234
          t4.1 k2.1 t0.1 t3.2 k1.2).trans (fifteenJNeg_swap12 _ _ _ _ _ _ _ _).symm
    · have l012 := S 0 1 2 (by decide) 0 1 3 (by decide) (by decide) (by decide)
      have l013 := S 0 1 3 (by decide) 0 1 2 (by decide) (by decide) (by decide)
      have l014 := S 0 1 4 (by decide) 0 1 4 (by decide) (by decide) (by decide)
      have l023 := A 0 2 3 (by decide) 0 2 3 (by decide) (by decide) (by decide)
      have l024 := S 0 2 4 (by decide) 0 3 4 (by decide) (by decide) (by decide)
      have l034 := S 0 3 4 (by decide) 0 2 4 (by decide) (by decide) (by decide)
      have l123 := A 1 2 3 (by decide) 1 2 3 (by decide) (by decide) (by decide)
      have l124 := S 1 2 4 (by decide) 1 3 4 (by decide) (by decide) (by decide)
      have l134 := S 1 3 4 (by decide) 1 2 4 (by decide) (by decide) (by decide)
      have l234 := A 2 3 4 (by decide) 2 3 4 (by decide) (by decide) (by decide)
      have t0 := (F 0 0 (by decide)).2.2.1 ⟨hu, hw⟩
      have t1 := (F 1 1 (by decide)).2.2.1 ⟨hu, hw⟩
      have k2 := K 2 3 (by decide) (by decide)
      have k3 := K 3 2 (by decide) (by decide)
      have t4 := (F 4 4 (by decide)).2.2.2 ⟨hu, hw⟩
      rcases Int.units_eq_one_or (M.sign ξ) with e | e
      · rw [if_neg (by rw [hsign, e]; decide), if_pos e]
        exact (fifteenJNeg_heq l012 l013 l014 l023 l024 l034 l123 l124 l134 l234
          t1.1 k3.1 t0.2 k2.2 t4.2).trans (fifteenJPos_swap23 _ _ _ _ _ _ _ _).symm
      · rw [if_pos (by rw [hsign, e]; decide), if_neg (by rw [e]; decide)]
        exact (fifteenJPos_heq l012 l013 l014 l023 l024 l034 l123 l124 l134 l234
          t4.1 k2.1 t0.1 k3.2 t1.2).trans (fifteenJNeg_swap23 _ _ _ _ _ _ _ _).symm
    · have l012 := S 0 1 2 (by decide) 0 1 2 (by decide) (by decide) (by decide)
      have l013 := S 0 1 3 (by decide) 0 1 4 (by decide) (by decide) (by decide)
      have l014 := S 0 1 4 (by decide) 0 1 3 (by decide) (by decide) (by decide)
      have l023 := S 0 2 3 (by decide) 0 2 4 (by decide) (by decide) (by decide)
      have l024 := S 0 2 4 (by decide) 0 2 3 (by decide) (by decide) (by decide)
      have l034 := A 0 3 4 (by decide) 0 3 4 (by decide) (by decide) (by decide)
      have l123 := S 1 2 3 (by decide) 1 2 4 (by decide) (by decide) (by decide)
      have l124 := S 1 2 4 (by decide) 1 2 3 (by decide) (by decide) (by decide)
      have l134 := A 1 3 4 (by decide) 1 3 4 (by decide) (by decide) (by decide)
      have l234 := A 2 3 4 (by decide) 2 3 4 (by decide) (by decide) (by decide)
      have t0 := (F 0 0 (by decide)).2.2.2 ⟨hu, hw⟩
      have t1 := (F 1 1 (by decide)).2.2.2 ⟨hu, hw⟩
      have t2 := (F 2 2 (by decide)).2.2.2 ⟨hu, hw⟩
      have k3 := K 3 4 (by decide) (by decide)
      have k4 := K 4 3 (by decide) (by decide)
      rcases Int.units_eq_one_or (M.sign ξ) with e | e
      · rw [if_neg (by rw [hsign, e]; decide), if_pos e]
        exact (fifteenJNeg_heq l012 l013 l014 l023 l024 l034 l123 l124 l134 l234
          t1.1 k3.1 t0.2 t2.2 k4.2).trans (fifteenJPos_swap34 _ _ _ _ _ _ _ _).symm
      · rw [if_pos (by rw [hsign, e]; decide), if_neg (by rw [e]; decide)]
        exact (fifteenJPos_heq l012 l013 l014 l023 l024 l034 l123 l124 l134 l234
          k4.1 t2.1 t0.1 k3.2 t1.2).trans (fifteenJNeg_swap34 _ _ _ _ _ _ _ _).symm
  · have hsign : (M.swap hxy).sign ξ' = M.sign ξ := by
      change M.swapSign x y ξ' = _
      unfold swapSign
      erw [hv, if_neg hb, he]
    have K : ∀ i, HEq (U' (ξ'.face i)) (U (ξ.face i)) ∧ HEq (D' (ξ'.face i)) (D (ξ.face i)) :=
      fun i => (H _ _ (by
        rw [Simplex.vertices_face, Simplex.vertices_face, hv,
          swapComplex_simplex_apply_notMem hxy hv hb i])).1 fun e => hb (by
        rw [Simplex.vertices_face] at e
        exact ⟨Finset.mem_of_mem_erase e.1, Finset.mem_of_mem_erase e.2⟩)
    have L := swappedLabels_triangle_notMem hxy dual f hv hb
    rw [hsign]
    split_ifs
    · exact fifteenJPos_heq (L 0 1 2 (by decide)) (L 0 1 3 (by decide)) (L 0 1 4 (by decide))
        (L 0 2 3 (by decide)) (L 0 2 4 (by decide)) (L 0 3 4 (by decide))
        (L 1 2 3 (by decide)) (L 1 2 4 (by decide)) (L 1 3 4 (by decide)) (L 2 3 4 (by decide))
        (K 4).1 (K 2).1 (K 0).1 (K 3).2 (K 1).2
    · exact fifteenJNeg_heq (L 0 1 2 (by decide)) (L 0 1 3 (by decide)) (L 0 1 4 (by decide))
        (L 0 2 3 (by decide)) (L 0 2 4 (by decide)) (L 0 3 4 (by decide))
        (L 1 2 3 (by decide)) (L 1 2 4 (by decide)) (L 1 3 4 (by decide)) (L 2 3 4 (by decide))
        (K 1).1 (K 3).1 (K 0).2 (K 2).2 (K 4).2

include P in
/-- The action of a state is that of the state with labels dualised along the exchanged
vertices. -/
theorem tenJAction_swap (f : M.Simplex 2 → ι) :
    tenJAction k J (M.swap hxy) (swappedLabels hxy dual f) = tenJAction k J M f := by
  classical
  let b := fun τ => Module.finBasis k (UpSpace J f τ)
  let e := M.swapEquiv x y 3
  choose b' hb' using fun τ' : (M.swap hxy).Simplex 3 => exists_turned_basis (k := k) hxy P f
    (e τ') τ' (vertices_swapEquiv M x y τ').symm (b (e τ'))
  rw [tenJAction_eq_sum_networkValue _ b', tenJAction_eq_sum_networkValue _ b]
  symm
  refine Fintype.sum_bijective (fun j τ' => j (e τ'))
    (Equiv.piCongrLeft (fun τ : M.Simplex 3 =>
      Fin (finrank k (UpSpace J f τ))) e).symm.bijective _ _ fun j => ?_
  symm
  refine Fintype.prod_equiv (M.swapEquiv x y 4) _ _ fun ξ' => ?_
  refine networkValue_swap hxy P f (fun τ τ' hv => ?_) _ _ (vertices_swapEquiv M x y ξ').symm
  obtain rfl : e τ' = τ :=
    Simplex.eq_of_vertices_eq ((vertices_swapEquiv M x y τ').trans hv)
  exact hb' τ' (j (e τ'))

end Turned

variable [Fintype ι] [DecidableEq ι]

open Classical in
/-- Exchanging two adjacent vertices does not change the state sum. -/
theorem craneYetterSum_swap (hJ : IsCompleteSimpleFamily k J) (B : VertexBases k J)
    (hxy : M.IsAdjacent x y) : craneYetterSum k J (M.swap hxy) B = craneYetterSum k J M B := by
  obtain ⟨dual, hdual, hiso, hdim⟩ := hJ.exists_dual_involution
  let P := fun a => (TraceDualPair.rightDual (J a)).ofIso (hiso a).some.symm
  let e : (M.swap hxy).Simplex 2 ≃ M.Simplex 2 := M.swapEquiv x y 2
  have he : ∀ σ, (e σ).vertices = σ.vertices := vertices_swapEquiv M x y
  have happ : ∀ f σ, swappedLabels hxy dual f σ =
      if x ∈ σ.vertices ∧ y ∈ σ.vertices then dual (f (e σ)) else f (e σ) := fun _ _ => rfl
  let E : (M.Simplex 2 → ι) ≃ ((M.swap hxy).Simplex 2 → ι) :=
    { toFun := swappedLabels hxy dual
      invFun := fun g σ => if x ∈ σ.vertices ∧ y ∈ σ.vertices then dual (g (e.symm σ))
        else g (e.symm σ)
      left_inv := fun f => funext fun σ => by
        have hv : (e.symm σ).vertices = σ.vertices :=
          (he (e.symm σ)).symm.trans (by rw [e.apply_symm_apply])
        simp only [happ, hv, e.apply_symm_apply]
        split_ifs <;> simp [hdual _]
      right_inv := fun g => funext fun σ => by
        simp only [happ, he, e.symm_apply_apply]
        split_ifs <;> simp [hdual _] }
  rw [craneYetterSum_eq_sum_tenJAction hJ B, craneYetterSum_eq_sum_tenJAction hJ B]
  refine (Fintype.sum_equiv E _ _ fun f => ?_).symm
  change _ = _ * (∏ σ, qdim k (J (swappedLabels hxy dual f σ))) *
    tenJAction k J (M.swap hxy) (swappedLabels hxy dual f)
  rw [tenJAction_swap hxy P f,
    ← (Fintype.card_congr (M.swapEquiv x y 1) :
      Fintype.card ((M.swap hxy).Simplex 1) = Fintype.card (M.Simplex 1))]
  congr 2
  refine (Fintype.prod_equiv e _ _ fun σ => ?_).symm
  rw [happ]
  split_ifs <;> simp [hdim]

/-- The state sum does not depend on the order of the vertices: two orders of one complex, with
signs related by the signs of the permutations of the vertices of each 4-simplex, give the same
state sum. -/
theorem craneYetterSum_eq_of_order (hJ : IsCompleteSimpleFamily k J) (B : VertexBases k J)
    (M M' : OrientedCombinatorialFourManifold V) (hfaces : M'.faces = M.faces)
    (hsign : ∀ (s : M.Simplex 4) (s' : M'.Simplex 4) (e : Equiv.Perm (Fin 5)),
      (∀ i, s'.1 i = s.1 (e i)) → M'.sign s' = M.sign s * Equiv.Perm.sign e) :
    craneYetterSum k J M' B = craneYetterSum k J M B := by
  classical
  induction hn : (Finset.univ.filter fun p : V × V =>
    M.order.lt p.1 p.2 ∧ M'.order.lt p.2 p.1).card using Nat.strong_induction_on
    generalizing M with
  | _ n ih =>
    set inverted := Finset.univ.filter fun p : V × V =>
      M.order.lt p.1 p.2 ∧ M'.order.lt p.2 p.1 with hI
    rcases inverted.eq_empty_or_nonempty with hempty | hne
    · have hno : ∀ a b, M.order.lt a b → ¬ M'.order.lt b a := fun a b h h' =>
        Finset.notMem_empty (a, b) (hempty ▸ Finset.mem_filter.2 ⟨Finset.mem_univ _, h, h'⟩)
      have hlt : ∀ a b, M'.order.lt a b ↔ M.order.lt a b := fun a b => by
        rcases (let _ := M.order; lt_trichotomy a b) with h | rfl | h
        · refine iff_of_true ?_ h
          rcases (let _ := M'.order; lt_trichotomy a b) with h' | rfl | h'
          · exact h'
          · exact absurd h (let _ := M.order; lt_irrefl a)
          · exact absurd h' (hno a b h)
        · exact iff_of_false (let _ := M'.order; lt_irrefl a) (let _ := M.order; lt_irrefl a)
        · exact iff_of_false (hno b a h) (let _ := M.order; lt_asymm h)
      suffices M' = M by rw [this]
      exact eq_of_order hfaces hlt fun s s' h => by simpa using hsign s s' 1 fun i => congrFun h i
    · obtain ⟨u, w, hmem, huw⟩ := M.exists_adjacent_inverted M' hne
      rw [← craneYetterSum_swap hJ B huw]
      refine ih _ ?_ (M.swap huw) hfaces (fun s s' e he => ?_) rfl
      · rw [← hn]
        refine Finset.card_lt_card ⟨fun p hp => ?_, fun hsub => ?_⟩
        · obtain ⟨-, h1, h2⟩ := Finset.mem_filter.1 hp
          refine Finset.mem_filter.2 ⟨Finset.mem_univ _, (huw.lt_swap_iff ⟨?_, ?_⟩).1 h1, h2⟩
          · rintro ⟨rfl, rfl⟩
            let _ := M.order
            change Equiv.swap p.1 p.2 p.1 < Equiv.swap p.1 p.2 p.2 at h1
            rw [Equiv.swap_apply_left, Equiv.swap_apply_right] at h1
            exact lt_asymm huw.lt h1
          · rintro ⟨rfl, rfl⟩
            let _ := M'.order
            exact lt_asymm h2 hmem
        · have := (Finset.mem_filter.1 (hsub (Finset.mem_filter.2
            ⟨Finset.mem_univ (u, w), huw.lt, hmem⟩))).2.1
          let _ := M.order
          change Equiv.swap u w u < Equiv.swap u w w at this
          rw [Equiv.swap_apply_left, Equiv.swap_apply_right] at this
          exact lt_asymm huw.lt this
      · obtain ⟨π, hπ, hs⟩ := swap_sign_eq huw s
        rw [hsign (M.swapEquiv u w 4 s) s' (π * e) fun i => by
          rw [he, hπ, Equiv.Perm.mul_apply], map_mul, ← mul_assoc, hs]

end StateSum

section Invariant

variable (k : Type w) [Field k] (C : Type u) [Category.{v} C] [Abelian C]
  [Linear k C] [MonoidalCategory C] [MonoidalPreadditive C] [MonoidalLinear k C]
  [RigidCategory C] [BraidedCategory C] [RibbonCategory C] [IsFusionCategory k C]
  [∀ s : SimpleClass C, HasScalarEnd_o k s.rep] [Finite (SimpleClass C)]
  [NeZero (sphericalDim k C)] {V : Type t} [DecidableEq V] [Fintype V]

open StateSum in
/-- The Crane–Yetter–Kauffman invariant does not depend on the order of the vertices. -/
theorem craneYetterInvariant_eq_of_order (M M' : OrientedCombinatorialFourManifold V)
    (hfaces : M'.faces = M.faces)
    (hsign : ∀ (x : M.Simplex 4) (y : M'.Simplex 4) (e : Equiv.Perm (Fin 5)),
      (∀ i, y.1 i = x.1 (e i)) → M'.sign y = M.sign x * Equiv.Perm.sign e) :
    craneYetterInvariant k C M' = craneYetterInvariant k C M := by
  classical
  have := isFiniteSemisimpleSpherical_of_isFusionCategory k (C := C)
  have := Fintype.ofFinite (SimpleClass C)
  unfold craneYetterInvariant
  convert! craneYetterSum_eq_of_order (k := k) (J := fun s : SimpleClass C => s.rep)
    (isCompleteSimpleFamily_rep k) (fun _ _ _ => Module.finBasis k _) M M' hfaces hsign

end Invariant

end Canon
