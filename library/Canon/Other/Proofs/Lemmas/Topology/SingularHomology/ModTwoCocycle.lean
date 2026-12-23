import Canon.Other.Proofs.LinkHomology.Spectrum.CupProduct
import Canon.Other.Proofs.LinkHomology.Spectrum.ModTwoCohomology
import Canon.Other.Proofs.Lemmas.Manifold.Hurewicz
import Canon.Other.Proofs.Lemmas.Topology.CupCochain
import Canon.Other.Proofs.Lemmas.Topology.SingularHomology.GroupCocycle

/-!
# One-cocycles modulo two and their products

A singular one-cocycle modulo two is a homomorphism on paths: its value on a path depends only on
the homotopy class and is additive, so on loops it is a homomorphism of the fundamental group, and
every homomorphism arises. The Alexander–Whitney products of a cochain of degree one or two with
a one-cochain are the products of the values on the front and the back face, and the product of a
two-cocycle with a one-cocycle vanishes on boundaries.

## Main results

* `Canon.LinkHomology.exists_loopHom`
* `Canon.LinkHomology.exists_cocycle_of_hom`
* `Canon.LinkHomology.evalChain_frontBack_boundary`
-/

noncomputable section

open Finset

namespace Canon

variable {X : Type} [TopologicalSpace X]

/-- The triangle on three of the vertices of a singular simplex. -/
def SingularSimplex.triangle {n : ℕ} (σ : SingularSimplex X n) (i j k : Fin (n + 1)) :
    SingularSimplex X 2 :=
  σ.comp ⟨stdSimplex.map ![i, j, k], stdSimplex.continuous_map _⟩

theorem SingularSimplex.face_eq_triangle (σ : SingularSimplex X 3) (i : Fin 4) :
    σ.face i = σ.triangle (i.succAbove 0) (i.succAbove 1) (i.succAbove 2) :=
  ContinuousMap.ext fun p => congrArg σ (congrArg (fun f => stdSimplex.map f p)
    (funext fun x => by fin_cases x <;> rfl))

theorem SingularSimplex.triangle_face {n : ℕ} (σ : SingularSimplex X (n + 1)) (l : Fin (n + 2))
    (i j k : Fin (n + 1)) :
    (σ.face l).triangle i j k = σ.triangle (l.succAbove i) (l.succAbove j) (l.succAbove k) := by
  refine ContinuousMap.ext fun p => congrArg σ ?_
  show stdSimplex.map l.succAbove (stdSimplex.map ![i, j, k] p) =
    stdSimplex.map ![l.succAbove i, l.succAbove j, l.succAbove k] p
  rw [show (![l.succAbove i, l.succAbove j, l.succAbove k] : Fin 3 → Fin (n + 2)) =
    l.succAbove ∘ ![i, j, k] from funext fun x => by fin_cases x <;> rfl,
    ← stdSimplex.map_comp_apply]

/-- The standard one-simplex as a path between its vertices. -/
def edgePath : Path (simplexVertex (0 : Fin 2)) (simplexVertex 1) where
  toFun := stdSimplexHomeomorphUnitInterval.symm
  continuous_toFun := stdSimplexHomeomorphUnitInterval.symm.continuous
  source' := stdSimplexHomeomorphUnitInterval.injective (by
    simp [simplexVertex, stdSimplex.vertex])
  target' := stdSimplexHomeomorphUnitInterval.injective (by
    simp [simplexVertex, stdSimplex.vertex])

namespace LinkHomology

/-- The value of a cochain on a face, given by the list of the vertices that are kept. -/
theorem valueOnFace_eq_of_vertices {n p : ℕ} (f : SingularSimplex X p → ZMod 2)
    (σ : SingularSimplex X n) {A : Finset (Fin (n + 1))} (h : Aᶜ.card = p + 1)
    {g : Fin (p + 1) → Fin (n + 1)} (hg : ∀ i, g i ∈ Aᶜ) (hmono : StrictMono g) :
    valueOnFace f σ A = f (σ.comp ⟨stdSimplex.map g, stdSimplex.continuous_map _⟩) := by
  rw [valueOnFace, dif_pos h, Finset.orderEmbOfFin_unique h hg hmono]

/-- The Alexander–Whitney square of two one-cochains. -/
theorem cupProductModTwo_one_one (f g : SingularSimplex X 1 → ZMod 2)
    (σ : SingularSimplex X 2) :
    cupProductModTwo 0 f g 2 σ = f (σ.edge 0 1) * g (σ.edge 1 2) := by
  have hz : ∀ U ∈ powersetCard 2 (univ : Finset (Fin 3)), U ≠ {0, 2} →
      ((CupI.part U false)ᶜ.card ≠ 2 ∨ (CupI.part U true)ᶜ.card ≠ 2) := by decide +kernel
  have hU : CupI.part ({0, 2} : Finset (Fin 3)) false = {2} ∧
      CupI.part ({0, 2} : Finset (Fin 3)) true = {0} := by decide +kernel
  rw [cupProductModTwo_eq_cupOmitting (k := 2) (by norm_num), cupOmitting, CupI.pairSum,
    Finset.sum_eq_single {0, 2} (fun U hU hne => (hz U hU hne).elim
      (fun h => mul_eq_zero_of_left (dif_neg h) _) fun h => mul_eq_zero_of_right _ (dif_neg h))
      (fun h => absurd (by decide) h),
    hU.1, hU.2, valueOnFace_eq_of_vertices f σ (g := ![0, 1]) (by decide) (by decide) (by decide),
    valueOnFace_eq_of_vertices g σ (g := ![1, 2]) (by decide) (by decide) (by decide)]
  rfl

/-- The Alexander–Whitney product of a two-cochain and a one-cochain. -/
theorem cupProductModTwo_two_one (f : SingularSimplex X 2 → ZMod 2)
    (g : SingularSimplex X 1 → ZMod 2) (σ : SingularSimplex X 3) :
    cupProductModTwo 0 f g 3 σ = f (σ.triangle 0 1 2) * g (σ.edge 2 3) := by
  have hz : ∀ U ∈ powersetCard 3 (univ : Finset (Fin 4)), U ≠ {0, 1, 3} →
      ((CupI.part U false)ᶜ.card ≠ 3 ∨ (CupI.part U true)ᶜ.card ≠ 2) := by decide +kernel
  have hU : CupI.part ({0, 1, 3} : Finset (Fin 4)) false = {3} ∧
      CupI.part ({0, 1, 3} : Finset (Fin 4)) true = {0, 1} := by decide +kernel
  rw [cupProductModTwo_eq_cupOmitting (k := 3) (by norm_num), cupOmitting, CupI.pairSum,
    Finset.sum_eq_single {0, 1, 3} (fun U hU hne => (hz U hU hne).elim
      (fun h => mul_eq_zero_of_left (dif_neg h) _) fun h => mul_eq_zero_of_right _ (dif_neg h))
      (fun h => absurd (by decide) h),
    hU.1, hU.2,
    valueOnFace_eq_of_vertices f σ (g := ![0, 1, 2]) (by decide) (by decide) (by decide),
    valueOnFace_eq_of_vertices g σ (g := ![2, 3]) (by decide) (by decide) (by decide)]
  rfl

variable {a : SingularSimplex X 1 → ZMod 2}

/-- A cocycle of degree one takes values that add up on the edges of a triangle. -/
theorem apply_edge_add (ha : modTwoCoboundary X 1 a = 0) (σ : SingularSimplex X 2) :
    a (σ.edge 0 2) = a (σ.edge 0 1) + a (σ.edge 1 2) := by
  have h : ∑ i : Fin 3, a (σ.face i) = 0 :=
    (modTwoCoboundary_apply X a σ).symm.trans (congrFun ha σ)
  rw [Fin.sum_univ_three, σ.face_zero_eq_edge, σ.face_one_eq_edge, σ.face_two_eq_edge] at h
  generalize a (σ.edge 0 2) = u, a (σ.edge 0 1) = v, a (σ.edge 1 2) = w at h ⊢
  revert u v w; decide

/-- A cocycle of degree two adds up to zero on the four triangles of a tetrahedron. -/
theorem apply_triangle_add {h : SingularSimplex X 2 → ZMod 2} (hh : modTwoCoboundary X 2 h = 0)
    (σ : SingularSimplex X 3) :
    h (σ.triangle 1 2 3) + h (σ.triangle 0 2 3) + h (σ.triangle 0 1 3) + h (σ.triangle 0 1 2) =
      0 := by
  have e : ∑ i : Fin 4, h (σ.face i) = 0 :=
    (modTwoCoboundary_apply X h σ).symm.trans (congrFun hh σ)
  rw [Fin.sum_univ_four] at e
  simp only [SingularSimplex.face_eq_triangle] at e
  exact e

/-- The front face times the back edge, as a cochain of degree three. -/
def frontBack (h : SingularSimplex X 2 → ZMod 2) (a : SingularSimplex X 1 → ZMod 2)
    (σ : SingularSimplex X 3) : ZMod 2 :=
  h (σ.triangle 0 1 2) * a (σ.edge 2 3)

theorem cupProductModTwo_eq_frontBack (h : SingularSimplex X 2 → ZMod 2)
    (g : SingularSimplex X 1 → ZMod 2) : cupProductModTwo 0 h g 3 = frontBack h g :=
  funext (cupProductModTwo_two_one h g)

/-- The product of a two-cocycle and a one-cocycle vanishes on boundaries. -/
theorem evalChain_frontBack_boundary {h : SingularSimplex X 2 → ZMod 2}
    (hh : modTwoCoboundary X 2 h = 0) (ha : modTwoCoboundary X 1 a = 0)
    (w : singularChains X 4) : evalChain (frontBack h a) (singularBoundary X 3 w) = 0 := by
  refine DFunLike.congr_fun (singularChains_addHom_ext
    (f := (evalChain (frontBack h a)).comp (singularBoundary X 3)) (g := 0) fun τ => ?_) w
  have h1 := apply_triangle_add hh (τ.face 4)
  have h2 := apply_edge_add ha (τ.triangle 2 3 4)
  have e : ∀ i j : Fin 3, (τ.triangle 2 3 4).edge i j = τ.edge (![2, 3, 4] i) (![2, 3, 4] j) :=
    fun i j => by
      refine ContinuousMap.ext fun p => congrArg τ ?_
      exact (stdSimplex.map_comp_apply (S := ℝ) ![i, j] ![(2 : Fin 5), 3, 4] p).trans
        (congrArg (fun f => stdSimplex.map f p) (funext fun x => by fin_cases x <;> rfl))
  simp only [SingularSimplex.triangle_face, e] at h1 h2
  simp only [AddMonoidHom.comp_apply, singularBoundary_toChain, map_sum, map_zsmul,
    evalChain_toChain, frontBack, SingularSimplex.triangle_face, SingularSimplex.edge_face,
    AddMonoidHom.zero_apply]
  rw [Fin.sum_univ_five]
  simp (config := { decide := true }) [Fin.succAbove, ZMod.neg_eq_self_mod_two] at h1 h2 ⊢
  generalize h (τ.triangle 1 2 3) = p, h (τ.triangle 0 2 3) = q, h (τ.triangle 0 1 3) = r,
    h (τ.triangle 0 1 2) = s, a (τ.edge 2 3) = u, a (τ.edge 3 4) = v, a (τ.edge 2 4) = w at h1 h2 ⊢
  revert p q r s u v w; decide

/-- A cocycle of degree one takes values that add up on the faces of a triangle. -/
theorem apply_face_add (ha : modTwoCoboundary X 1 a = 0) (σ : SingularSimplex X 2) :
    a (σ.face 1) = a (σ.face 2) + a (σ.face 0) := by
  rw [σ.face_zero_eq_edge, σ.face_one_eq_edge, σ.face_two_eq_edge]
  exact apply_edge_add ha σ

/-- The value of a cocycle on a path is additive. -/
theorem apply_pathSimplex_trans (ha : modTwoCoboundary X 1 a = 0) {x y z : X} (p : Path x y)
    (q : Path y z) :
    a (Hurewicz.pathSimplex (p.trans q)) =
      a (Hurewicz.pathSimplex p) + a (Hurewicz.pathSimplex q) := by
  obtain ⟨f, e1, e0, e2⟩ := Hurewicz.exists_triangle_trans p q
  have h := apply_face_add ha f
  rw [← e1, ← e0, ← e2]
  exact h

/-- The value of a cocycle on a constant path is zero. -/
theorem apply_pathSimplex_refl (ha : modTwoCoboundary X 1 a = 0) (x : X) :
    a (Hurewicz.pathSimplex (Path.refl x)) = 0 := by
  have h := apply_edge_add ha (ContinuousMap.const _ x)
  exact left_eq_add.1 h

/-- The value of a cocycle on a path depends on its homotopy class only. -/
theorem apply_pathSimplex_homotopic (ha : modTwoCoboundary X 1 a = 0) {x y : X} {p q : Path x y}
    (h : p.Homotopic q) : a (Hurewicz.pathSimplex p) = a (Hurewicz.pathSimplex q) := by
  obtain ⟨f, g, e1, e2, e3, e4, e5⟩ := Hurewicz.exists_triangles_homotopic h
  have hf := apply_face_add ha f
  have hg := apply_face_add ha g
  simp only [SingularSimplex.face] at hf hg
  rw [show (f.comp ⟨stdSimplex.map (1 : Fin 3).succAbove, stdSimplex.continuous_map _⟩) =
    g.comp ⟨stdSimplex.map (1 : Fin 3).succAbove, stdSimplex.continuous_map _⟩ from e5] at hf
  have := hf.symm.trans hg
  rw [show a (f.comp ⟨stdSimplex.map (2 : Fin 3).succAbove, stdSimplex.continuous_map _⟩) =
      a (Hurewicz.pathSimplex p) from congrArg a e2,
    show a (f.comp ⟨stdSimplex.map (0 : Fin 3).succAbove, stdSimplex.continuous_map _⟩) =
      a (Hurewicz.pathSimplex (Path.refl y)) from congrArg a e1,
    show a (g.comp ⟨stdSimplex.map (2 : Fin 3).succAbove, stdSimplex.continuous_map _⟩) =
      a (Hurewicz.pathSimplex (Path.refl x)) from congrArg a e4,
    show a (g.comp ⟨stdSimplex.map (0 : Fin 3).succAbove, stdSimplex.continuous_map _⟩) =
      a (Hurewicz.pathSimplex q) from congrArg a e3,
    apply_pathSimplex_refl ha, apply_pathSimplex_refl ha, add_zero, zero_add] at this
  exact this

variable [PathConnectedSpace X] (x₀ : X)

/-- A cocycle gives a homomorphism of the fundamental group by its values on loops, and on every
simplex it is this homomorphism on the closed up edge plus a function of the two ends. -/
theorem exists_loopHom (ha : modTwoCoboundary X 1 a = 0) :
    ∃ A : FundamentalGroup X x₀ →* Multiplicative (ZMod 2),
      (∀ l : Path x₀ x₀, (A (FundamentalGroup.fromPath (Path.Homotopic.Quotient.mk l))).toAdd =
        a (Hurewicz.pathSimplex l)) ∧
      ∀ τ : SingularSimplex X 1,
        a τ = (A (GroupCocycle.loopAlong x₀ τ (simplexVertex 0) (simplexVertex 1))).toAdd +
          (a (Hurewicz.pathSimplex (GroupCocycle.basePath x₀ (τ (simplexVertex 0)))) +
            a (Hurewicz.pathSimplex (GroupCocycle.basePath x₀ (τ (simplexVertex 1))))) := by
  let A₀ : FundamentalGroup X x₀ → Multiplicative (ZMod 2) := fun γ =>
    Quotient.liftOn γ (fun l => Multiplicative.ofAdd (a (Hurewicz.pathSimplex l)))
      fun _ _ h => congrArg _ (apply_pathSimplex_homotopic ha h)
  let A : FundamentalGroup X x₀ →* Multiplicative (ZMod 2) := MonoidHom.mk' A₀ fun γ δ => by
    induction γ using Quotient.inductionOn with | _ p
    induction δ using Quotient.inductionOn with | _ q
    exact congrArg Multiplicative.ofAdd
      ((apply_pathSimplex_trans ha q p).trans (add_comm _ _))
  refine ⟨A, fun _ => rfl, fun τ => ?_⟩
  let e := edgePath
  have hτ : Hurewicz.pathSimplex (e.map τ.continuous) = τ :=
    ContinuousMap.ext fun s => congrArg τ (stdSimplexHomeomorphUnitInterval.symm_apply_apply s)
  have hsymm : ∀ {x y : X} (p : Path x y),
      a (Hurewicz.pathSimplex p.symm) = a (Hurewicz.pathSimplex p) := fun {x y} p => by
    have h' := apply_pathSimplex_homotopic ha
      (Path.Homotopic.symm ⟨Path.Homotopy.reflTransSymm p⟩)
    rw [apply_pathSimplex_trans ha, apply_pathSimplex_refl ha] at h'
    generalize a (Hurewicz.pathSimplex p) = u, a (Hurewicz.pathSimplex p.symm) = v at h' ⊢
    revert u v; decide
  have hloop : (A (GroupCocycle.loopAlong x₀ τ (simplexVertex 0) (simplexVertex 1))).toAdd =
      a (Hurewicz.pathSimplex (GroupCocycle.basePath x₀ (τ (simplexVertex 0)))) +
        (a τ + a (Hurewicz.pathSimplex (GroupCocycle.basePath x₀ (τ (simplexVertex 1))))) := by
    rw [GroupCocycle.loopAlong_eq_closedPath x₀ τ e, GroupCocycle.closedPath,
      ← Path.Homotopic.Quotient.mk_symm, ← Path.Homotopic.Quotient.mk_trans,
      ← Path.Homotopic.Quotient.mk_trans]
    show a (Hurewicz.pathSimplex _) = _
    rw [apply_pathSimplex_trans ha, apply_pathSimplex_trans ha, hsymm, hτ]
  rw [hloop]
  generalize a τ = u, a (Hurewicz.pathSimplex (GroupCocycle.basePath x₀ (τ (simplexVertex 0)))) = v,
    a (Hurewicz.pathSimplex (GroupCocycle.basePath x₀ (τ (simplexVertex 1)))) = w
  revert u v w; decide

/-- Every homomorphism of the fundamental group is given by a cocycle on its loops. -/
theorem exists_cocycle_of_hom (A : FundamentalGroup X x₀ →* Multiplicative (ZMod 2)) :
    ∃ a : SingularSimplex X 1 → ZMod 2, modTwoCoboundary X 1 a = 0 ∧
      ∀ l : Path x₀ x₀, (A (FundamentalGroup.fromPath (Path.Homotopic.Quotient.mk l))).toAdd =
        a (Hurewicz.pathSimplex l) := by
  refine ⟨fun τ => (A (GroupCocycle.loopAlong x₀ τ (simplexVertex 0) (simplexVertex 1))).toAdd,
    funext fun σ => ?_, fun l => ?_⟩
  · rw [modTwoCoboundary_apply, Fin.sum_univ_three]
    simp only [SingularSimplex.face, GroupCocycle.loopAlong_comp]
    have hv : ∀ (i : Fin 3) (j : Fin 2),
        (⟨stdSimplex.map i.succAbove, stdSimplex.continuous_map _⟩ :
          C(stdSimplex ℝ (Fin 2), stdSimplex ℝ (Fin 3))) (simplexVertex j) =
          simplexVertex (i.succAbove j) := fun i j => stdSimplex.map_vertex _ _
    simp only [hv]
    rw [show (0 : Fin 3).succAbove 0 = 1 from rfl, show (0 : Fin 3).succAbove 1 = 2 from rfl,
      show (1 : Fin 3).succAbove 0 = 0 from rfl, show (1 : Fin 3).succAbove 1 = 2 from rfl,
      show (2 : Fin 3).succAbove 0 = 0 from rfl, show (2 : Fin 3).succAbove 1 = 1 from rfl,
      ← GroupCocycle.loopAlong_mul x₀ σ (simplexVertex 0) (simplexVertex 1) (simplexVertex 2),
      map_mul, toAdd_mul]
    show _ = (0 : ZMod 2)
    generalize (A (GroupCocycle.loopAlong x₀ σ (simplexVertex 1) (simplexVertex 2))).toAdd = u,
      (A (GroupCocycle.loopAlong x₀ σ (simplexVertex 0) (simplexVertex 1))).toAdd = v
    revert u v; decide
  · let e := edgePath
    have hv : ∀ i : Fin 2, Hurewicz.pathSimplex l (simplexVertex i) = x₀ := fun i => by
      fin_cases i <;> simp [Hurewicz.pathSimplex, simplexVertex, stdSimplex.vertex]
    beta_reduce
    rw [GroupCocycle.loopAlong_eq_closedPath x₀ (Hurewicz.pathSimplex l) e,
      GroupCocycle.closedPath_eq_of_eq x₀ _ (hv 0).symm (hv 1).symm]
    refine congrArg (fun q => (A (FundamentalGroup.fromPath
      (Path.Homotopic.Quotient.mk q))).toAdd) (Path.ext (funext fun t => ?_))
    exact (congrArg l (stdSimplexHomeomorphUnitInterval.apply_symm_apply t)).symm

end LinkHomology

end Canon

end
