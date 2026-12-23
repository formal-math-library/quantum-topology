import Canon.Other.Proofs.Lemmas.Topology.SingularHomology.StraightSimplex
import Canon.Other.Proofs.Manifold.FirstHomology
import Mathlib.AlgebraicTopology.FundamentalGroupoid.SimplyConnected

/-!
# Two-cocycles of the fundamental group on a torus

In a path-connected space without second homology a two-cocycle of the fundamental group takes
the same value on `(a, b)` and `(b, a)` when `a` and `b` are the coordinate loops of a map of the
torus: a singular triangle gives a pair of group elements after its vertices are joined to the
base point, and the two triangles of the torus bound.
-/

noncomputable section


namespace Canon.GroupCocycle

variable {X : Type} [TopologicalSpace X] [PathConnectedSpace X] (x₀ : X)

open scoped Classical in
/-- Chosen paths from the base point, the constant one to the base point itself. -/
def basePath (x : X) : Path x₀ x :=
  if h : x₀ = x then (Path.refl x₀).cast rfl h.symm else PathConnectedSpace.somePath x₀ x

/-- A path closed up to a loop at the base point. -/
def closedPath {a b : X} (p : Path a b) : FundamentalGroup X x₀ :=
  FundamentalGroup.fromPath ((Path.Homotopic.Quotient.mk (basePath x₀ a)).trans
    ((Path.Homotopic.Quotient.mk p).trans (Path.Homotopic.Quotient.mk (basePath x₀ b)).symm))

theorem closedPath_eq_of_eq {a b : X} (p : Path a b) (ha : x₀ = a) (hb : x₀ = b) :
    closedPath x₀ p = FundamentalGroup.fromPath (Path.Homotopic.Quotient.mk (p.cast ha hb)) := by
  subst ha hb
  have h : Path.Homotopic.Quotient.mk (basePath x₀ x₀) = Path.Homotopic.Quotient.refl x₀ := by
    rw [basePath, dif_pos rfl]
    rfl
  rw [closedPath, h, Path.Homotopic.Quotient.refl_trans,
    show (Path.Homotopic.Quotient.refl x₀).symm = Path.Homotopic.Quotient.refl x₀ from
      congrArg Path.Homotopic.Quotient.mk Path.refl_symm,
    Path.Homotopic.Quotient.trans_refl]
  rfl

theorem closedPath_trans {a b c : X} (p : Path a b) (q : Path b c) :
    closedPath x₀ (p.trans q) = closedPath x₀ q * closedPath x₀ p := by
  rw [closedPath, closedPath, closedPath, FundamentalGroup.mul_def]
  congr 1
  simp only [Path.Homotopic.Quotient.mk_trans, Path.Homotopic.Quotient.trans_assoc]
  rw [← Path.Homotopic.Quotient.trans_assoc
      (Path.Homotopic.Quotient.mk (basePath x₀ b)).symm,
    Path.Homotopic.Quotient.symm_trans, Path.Homotopic.Quotient.refl_trans]

variable {T S : Type*} [TopologicalSpace T] [TopologicalSpace S] [SimplyConnectedSpace T]

/-- The loop along the image of a path between two points of a simply connected space. -/
def loopAlong (g : C(T, X)) (u v : T) : FundamentalGroup X x₀ :=
  closedPath x₀ ((PathConnectedSpace.somePath u v).map g.continuous)

theorem loopAlong_eq_closedPath (g : C(T, X)) {u v : T} (p : Path u v) :
    loopAlong x₀ g u v = closedPath x₀ (p.map g.continuous) := by
  have h : Path.Homotopic.Quotient.mk ((PathConnectedSpace.somePath u v).map g.continuous) =
      Path.Homotopic.Quotient.mk (p.map g.continuous) :=
    Path.Homotopic.Quotient.eq.2 ((SimplyConnectedSpace.paths_homotopic _ p).map g)
  rw [loopAlong, closedPath, closedPath, h]

theorem loopAlong_mul (g : C(T, X)) (u v w : T) :
    loopAlong x₀ g v w * loopAlong x₀ g u v = loopAlong x₀ g u w := by
  rw [loopAlong_eq_closedPath x₀ g ((PathConnectedSpace.somePath u v).trans
    (PathConnectedSpace.somePath v w)), Path.map_trans, closedPath_trans]
  rfl

theorem loopAlong_comp [SimplyConnectedSpace S] (g : C(T, X)) (h : C(S, T)) (u v : S) :
    loopAlong x₀ (g.comp h) u v = loopAlong x₀ g (h u) (h v) := by
  rw [loopAlong_eq_closedPath x₀ g ((PathConnectedSpace.somePath u v).map h.continuous)]
  rfl

instance (n : ℕ) : SimplyConnectedSpace (stdSimplex ℝ (Fin (n + 1))) := inferInstance

variable {A : Type} [AddCommGroup A]

/-- A function of pairs of group elements as a function of singular triangles. -/
def triangleValue (f : FundamentalGroup X x₀ → FundamentalGroup X x₀ → A)
    (σ : SingularSimplex X 2) : A :=
  f (loopAlong x₀ σ (simplexVertex 1) (simplexVertex 2))
    (loopAlong x₀ σ (simplexVertex 0) (simplexVertex 1))

theorem evalChain_triangleValue_boundary {f : FundamentalGroup X x₀ → FundamentalGroup X x₀ → A}
    (hf : ∀ g h k, f h k - f (g * h) k + f g (h * k) - f g h = 0) (b : singularChains X 3) :
    evalChain (triangleValue x₀ f) (singularBoundary X 2 b) = 0 := by
  refine DFunLike.congr_fun (singularChains_addHom_ext
    (f := (evalChain (triangleValue x₀ f)).comp (singularBoundary X 2)) (g := 0) fun σ => ?_) b
  have hvert : ∀ (i : Fin 4) (j : Fin 3),
      (⟨stdSimplex.map i.succAbove, stdSimplex.continuous_map _⟩ :
        C(stdSimplex ℝ (Fin 3), stdSimplex ℝ (Fin 4))) (simplexVertex j) =
        simplexVertex (i.succAbove j) := fun i j => stdSimplex.map_vertex _ _
  have hface : ∀ i : Fin 4, triangleValue x₀ f (σ.face i) =
      f (loopAlong x₀ σ (simplexVertex (i.succAbove 1)) (simplexVertex (i.succAbove 2)))
        (loopAlong x₀ σ (simplexVertex (i.succAbove 0)) (simplexVertex (i.succAbove 1))) :=
    fun i => by
      simp only [triangleValue, SingularSimplex.face, loopAlong_comp, hvert]
  simp only [AddMonoidHom.comp_apply, singularBoundary_toChain, map_sum, map_zsmul,
    evalChain_toChain, hface, AddMonoidHom.zero_apply]
  refine (Fin.sum_univ_four _).trans ?_
  have key := hf (loopAlong x₀ σ (simplexVertex 2) (simplexVertex 3))
    (loopAlong x₀ σ (simplexVertex 1) (simplexVertex 2))
    (loopAlong x₀ σ (simplexVertex 0) (simplexVertex 1))
  rw [loopAlong_mul, loopAlong_mul] at key
  simp [Fin.succAbove]
  linear_combination (norm := abel) -key

/-- The plane onto the torus, the unit square its fundamental domain. -/
def planeToTorus : C(ℝ × ℝ, Circle × Circle) where
  toFun p := (Circle.exp (2 * Real.pi * p.1), Circle.exp (2 * Real.pi * p.2))
  continuous_toFun := by fun_prop

theorem straightSimplex_vertex {n : ℕ} (v : Fin (n + 1) → ℝ × ℝ) (i : Fin (n + 1)) :
    straightSimplex v (simplexVertex i) = v i := by
  simp [straightSimplex, simplexVertex, stdSimplex.vertex, Pi.single_apply]

/-- In a path-connected space without second homology, a two-cocycle of the fundamental group is
symmetric on the two coordinate loops of a map of the torus. -/
theorem apply_comm_of_torus (F : C(Circle × Circle, X)) [Subsingleton (singularHomology 2 X)]
    {A : Type} [AddCommGroup A]
    {f : FundamentalGroup X (F (1, 1)) → FundamentalGroup X (F (1, 1)) → A}
    (hf : ∀ g h k, f h k - f (g * h) k + f g (h * k) - f g h = 0) :
    let a := curveClass (F.comp ⟨fun z => (z, 1), by fun_prop⟩)
    let b := curveClass (F.comp ⟨fun z => (1, z), by fun_prop⟩)
    f a b = f b a := by
  intro a b
  let g : C(ℝ × ℝ, X) := F.comp planeToTorus
  let σ₁ : SingularSimplex X 2 := g.comp (straightSimplex ![(0, 0), (1, 0), (1, 1)])
  let σ₂ : SingularSimplex X 2 := g.comp (straightSimplex ![(0, 0), (0, 1), (1, 1)])
  have hedge : ∀ u v : ℝ × ℝ, ∀ d : ℤ × ℤ,
      g.comp (straightSimplex ![u + ((d.1 : ℝ), (d.2 : ℝ)), v + ((d.1 : ℝ), (d.2 : ℝ))]) =
        g.comp (straightSimplex ![u, v]) := fun u v d => by
    ext1 s
    have hs : s.1 0 + s.1 1 = 1 := (Fin.sum_univ_two _).symm.trans s.2.2
    refine congrArg F (Prod.ext (Circle.exp_eq_exp.2 ⟨d.1, ?_⟩) (Circle.exp_eq_exp.2 ⟨d.2, ?_⟩)) <;>
      simp [straightSimplex, Fin.sum_univ_two]
    · linear_combination 2 * Real.pi * (d.1 : ℝ) * hs
    · linear_combination 2 * Real.pi * (d.2 : ℝ) * hs
  have hface : ∀ (v : Fin 3 → ℝ × ℝ) (i : Fin 3),
      SingularSimplex.face (g.comp (straightSimplex v) : SingularSimplex X 2) i =
        g.comp (straightSimplex (v ∘ i.succAbove)) := fun v i => by
    rw [SingularSimplex.face, ContinuousMap.comp_assoc]
    exact congrArg g.comp (ContinuousMap.ext fun t => (straightSimplex_comp v i.succAbove t).symm)
  have hcyc : σ₁.toChain - σ₂.toChain ∈ singularCycles X 1 := by
    show singularBoundary X 1 _ = 0
    rw [map_sub, singularBoundary_toChain, singularBoundary_toChain]
    simp only [σ₁, σ₂, hface]
    refine (congrArg₂ (· - ·) (Fin.sum_univ_three _) (Fin.sum_univ_three _)).trans ?_
    have e : ∀ p q r : ℝ × ℝ, ![p, q, r] ∘ Fin.succAbove 0 = ![q, r] ∧
        ![p, q, r] ∘ Fin.succAbove 1 = ![p, r] ∧ ![p, q, r] ∘ Fin.succAbove 2 = ![p, q] :=
      fun p q r => ⟨by ext1 i; fin_cases i <;> rfl, by ext1 i; fin_cases i <;> rfl,
        by ext1 i; fin_cases i <;> rfl⟩
    rw [(e _ _ _).1, (e _ _ _).2.1, (e _ _ _).2.2, (e _ _ _).1, (e _ _ _).2.1, (e _ _ _).2.2]
    have h1 := hedge (0, 0) (0, 1) (1, 0)
    have h2 := hedge (0, 0) (1, 0) (0, 1)
    norm_num at h1 h2
    rw [h1, h2]
    simp
    abel
  obtain ⟨w, hw⟩ := (cycleClass_eq_zero_iff ⟨_, hcyc⟩).1 (Subsingleton.elim _ _)
  have h0 := evalChain_triangleValue_boundary (F (1, 1)) hf w
  rw [hw, map_sub, evalChain_toChain, evalChain_toChain, sub_eq_zero] at h0
  have hbase : ∀ i j : ℤ, F (1, 1) = g ((i : ℝ), (j : ℝ)) := fun i j => by
    refine congrArg F (Prod.ext ?_ ?_) <;>
      exact (Circle.exp_two_pi_mul_int _).symm
  have hseg : ∀ (u v : ℝ × ℝ) (p : Path u v) (c : C(Circle, Circle × Circle))
      (hu : F (1, 1) = g u) (hv : F (1, 1) = g v) (hc : c 1 = (1, 1)),
      (∀ t, planeToTorus (p t) = c (circlePath t)) →
      loopAlong (F (1, 1)) g u v = FundamentalGroup.fromPath (Path.Homotopic.Quotient.mk
        ((circlePath.map (F.comp c).continuous).cast (congrArg F hc.symm) (congrArg F hc.symm)))
        := by
    intro u v p c hu hv hc h
    rw [loopAlong_eq_closedPath _ g p, closedPath_eq_of_eq _ _ hu hv]
    refine congrArg (fun q => FundamentalGroup.fromPath (Path.Homotopic.Quotient.mk q)) ?_
    ext t
    exact congrArg F (h t)
  let px : ∀ s : ℝ, Path ((0 : ℝ), s) ((1 : ℝ), s) := fun s =>
    { toFun := fun t => ((t : ℝ), s), source' := by simp, target' := by simp }
  let py : ∀ s : ℝ, Path (s, (0 : ℝ)) (s, (1 : ℝ)) := fun s =>
    { toFun := fun t => (s, (t : ℝ)), source' := by simp, target' := by simp }
  have hx : ∀ s : ℤ, loopAlong (F (1, 1)) g (0, (s : ℝ)) (1, (s : ℝ)) = a := fun s =>
    hseg _ _ (px s) ⟨fun z => (z, 1), by fun_prop⟩ (by simpa using hbase 0 s)
      (by simpa using hbase 1 s) rfl fun t => Prod.ext rfl (Circle.exp_two_pi_mul_int s)
  have hy : ∀ s : ℤ, loopAlong (F (1, 1)) g ((s : ℝ), 0) ((s : ℝ), 1) = b := fun s =>
    hseg _ _ (py s) ⟨fun z => (1, z), by fun_prop⟩ (by simpa using hbase s 0)
      (by simpa using hbase s 1) rfl fun t => Prod.ext (Circle.exp_two_pi_mul_int s) rfl
  simp only [triangleValue, σ₁, σ₂, loopAlong_comp, straightSimplex_vertex] at h0
  simp at h0
  have hx0 := hx 0
  have hx1 := hx 1
  have hy0 := hy 0
  have hy1 := hy 1
  simp only [Int.cast_zero, Int.cast_one] at hx0 hx1 hy0 hy1
  rw [hx0, hx1, hy0, hy1] at h0
  exact h0.symm

end Canon.GroupCocycle
