import Canon.RepresentationTheory.Modular.MomentGraph.DistinguishedBasis
import Canon.RepresentationTheory.Modular.MomentGraph.ZModule

open TensorProduct MomentGraph

namespace MomentGraphZModuleSanity

section Fiber

variable {R σ V : Type*} [CommRing R] (ev : σ → V) (M : Submodule R (σ → R))

/-- Over the whole vertex set, `M_V = M`.
Catalogue: rt-def-stalk-costalk-sanity-1. -/
theorem fiberMeet_univ : Submodule.fiberMeet ev Set.univ M = M :=
  inf_eq_left.2 fun _ _ => Submodule.mem_pi.2 fun γ hγ => absurd (Set.mem_univ (ev γ)) hγ

/-- Over the empty set, `M_∅ = 0`.
Catalogue: rt-def-stalk-costalk-sanity-2. -/
theorem fiberMeet_empty : Submodule.fiberMeet ev ∅ M = ⊥ :=
  eq_bot_iff.2 fun v hv => (Submodule.mem_bot R).2 <| funext fun γ =>
    (Submodule.mem_bot R).1 (Submodule.mem_pi.1 (Submodule.mem_inf.1 hv).2 γ (by simp))

/-- The restriction of every `m ∈ M` to `ev⁻¹ I` lies in `M^I` (not only those of `M_I`).
Catalogue: rt-def-stalk-costalk-sanity-3. -/
theorem restrict_mem_fiberImage (I : Set V) {v : σ → R} (hv : v ∈ M) :
    (fun γ : {γ // ev γ ∈ I} => v γ) ∈ Submodule.fiberImage ev I M :=
  ⟨v, hv, rfl⟩

end Fiber

section ZMod

variable {Y V E : Type*} [AddCommGroup Y] (G : MomentGraph Y V E) (T : Type*) [CommRing T]

/-- If no edge has both ends in `I`, nothing is inverted: `Q_I = S`.
Catalogue: rt-con-generic-localization-q-i-scalar-extension-m-q-i-sanity-1. -/
theorem edgeLabelSubmonoid_eq_bot {I : Set V} (h : ∀ e, G.src e ∈ I → G.tgt e ∉ I) :
    G.edgeLabelSubmonoid T I = ⊥ :=
  le_bot_iff.1 <| Submonoid.closure_le.2 fun _ ⟨e, hs, ht, _⟩ => absurd ht (h e hs)

/-- The label of an edge of `Ĝ_I` becomes a unit in `Q_I`.
Catalogue: rt-con-generic-localization-q-i-scalar-extension-m-q-i-sanity-2. -/
theorem isUnit_labelSym {I : Set V} (e : E) (hs : G.src e ∈ I) (ht : G.tgt e ∈ I) :
    IsUnit (algebraMap (SymmetricAlgebra T (T ⊗[ℤ] Y)) (Localization (G.edgeLabelSubmonoid T I))
      (G.labelSym T e)) :=
  IsLocalization.map_units (S := Localization (G.edgeLabelSubmonoid T I))
    (⟨G.labelSym T e, Submonoid.subset_closure ⟨e, hs, ht, rfl⟩⟩ : G.edgeLabelSubmonoid T I)

variable (I : Set V) (M : Type*) [AddCommGroup M] [Module (SymmetricAlgebra T (T ⊗[ℤ] Y)) M]
  [Module (G.localStructureAlgebra T I) M]
  [IsScalarTower (SymmetricAlgebra T (T ⊗[ℤ] Y)) (G.localStructureAlgebra T I) M]

/-- For `J ⊇ I` the map `M → M^J` has the kernel of `M → M_{Q_I}` (zero for torsion-free `M`
when the labels of `Ĝ_I` are nonzero in `S`).
Catalogue: rt-def-stalk-costalk-z-module-sanity-1. -/
theorem ker_moduleUpperMap_of_subset {J : Set V} (h : I ⊆ J) :
    LinearMap.ker (G.moduleUpperMap T I M J) =
      LinearMap.ker (LocalizedModule.mkLinearMap (G.edgeLabelSubmonoid T I) M) := by
  have h0 : (⨆ (x : I) (_ : x.1 ∉ J), G.genericSummand T I M x) = ⊥ :=
    iSup_eq_bot.2 fun x => iSup_eq_bot.2 fun hx => absurd (h x.2) hx
  rw [MomentGraph.moduleUpperMap, LinearMap.ker_comp, Submodule.ker_mkQ, h0, Submodule.comap_bot]

/-- `M_x ⊆ M_{[x]} ⊆ M^x` (the costalk mapped to the stalk).
Catalogue: rt-def-stalk-costalk-z-module-sanity-2. -/
theorem costalk_le_intermediate_le_stalk (x : V) :
    (G.moduleLower T I M {x}).map (G.moduleUpperMap T I M {x}) ≤ G.moduleIntermediate T I M x ∧
      G.moduleIntermediate T I M x ≤ G.moduleUpper T I M {x} := by
  refine ⟨Submodule.map_mono (Submodule.comap_mono (biSup_mono fun y hy => ?_)),
    LinearMap.map_le_range⟩
  show ¬ G.order.lt x y.1
  rw [show y.1 = x from hy]
  exact @lt_irrefl V G.order.toPreorder x

/-- On one vertex, `Z({x})` is its own costalk: the whole of `Z({x})_{Q}` is the summand at `x`.
Catalogue: rt-def-stalk-costalk-z-module-sanity-3. -/
theorem moduleLower_singleton_eq_top (x : V) :
    G.moduleLower T {x} (G.localStructureAlgebra T {x}) {x} = ⊤ := by
  refine eq_top_iff.2 fun m _ => Submodule.mem_comap.2 <|
    Submodule.mem_iSup_of_mem ⟨x, Set.mem_singleton x⟩ <|
      Submodule.mem_iSup_of_mem (Set.mem_singleton x) <| (Submodule.mem_iInf _).2 fun z => ?_
  have key : z • m = z.1 ⟨x, Set.mem_singleton x⟩ • m := by
    refine Subtype.ext (funext fun y => ?_)
    obtain ⟨y, hy⟩ := y
    obtain rfl : y = x := hy
    rfl
  rw [LinearMap.mem_ker, LinearMap.sub_apply, IsLocalizedModule.map_apply, Algebra.lsmul_coe,
    LinearMap.smul_apply, LinearMap.id_apply]
  beta_reduce
  rw [key, map_smul, sub_self]

end ZMod

section Sheaves

variable {Y V E : Type*} [AddCommGroup Y] {G : MomentGraph Y V E} {T : Type*} [CommRing T]
  (F : G.Sheaf T)

/-- A vertex with zero stalk is not in the support.
Catalogue: rt-def-support-stalk-costalk-intermediate-module-m-x-sheaf-sanity-1. -/
theorem not_mem_support (x : V) [Subsingleton (F.stalk x)] : x ∉ F.support :=
  fun h => not_nontrivial_iff_subsingleton.2 ‹_› h

/-- With no edge `x → y`, `M_{[x]} = M^x`.
Catalogue: rt-def-support-stalk-costalk-intermediate-module-m-x-sheaf-sanity-2. -/
theorem intermediate_eq_top (x : V) (h : ∀ e, G.src e ≠ x) : F.intermediate x = ⊤ :=
  eq_top_iff.2 fun _ _ => LinearMap.mem_ker.2 (funext fun e => absurd e.2 (h e.1))

/-- `M_x ⊆ M_{[x]}`, and the costalk at `y` is killed by `ρ_{y,E}` for edges `E : x → y` ending
at `y` (which `M_{[y]}` does not see).
Catalogue: rt-def-support-stalk-costalk-intermediate-module-m-x-sheaf-sanity-3. -/
theorem costalk_le (x : V) (e : E) : F.costalk x ≤ F.intermediate x ∧
    F.costalk (G.tgt e) ≤ LinearMap.ker (F.restr _ e (Or.inr rfl)).hom :=
  ⟨fun _ hm => LinearMap.mem_ker.2 (funext fun e => LinearMap.mem_ker.1
      ((Submodule.mem_iInf _).1 ((Submodule.mem_iInf _).1 hm e.1) (Or.inl e.2.symm))),
    fun _ hm => (Submodule.mem_iInf _).1 ((Submodule.mem_iInf _).1 hm e) (Or.inr rfl)⟩

/-- `Z` acts on `B(w) = Γ(B(w))` through `Z({≤ w})`: a `z` vanishing on `{≤ w}` acts by `0`.
Catalogue: rt-def-z-module-b-global-sections-braden-macpherson-sheaf-sanity-1. -/
theorem sectionsAction_eq_zero {w : V} (hF : F.IsBradenMacPherson w) (z : G.structureAlgebra T)
    (hz : ∀ x, G.order.le x w → z.1 ⟨x, trivial⟩ = 0) (m : F.globalSections) :
    F.sectionsAction z m = 0 := by
  refine Subtype.ext (funext fun x => ?_)
  show z.1 x • m.1 x = 0
  by_cases hx : G.order.le x.1 w
  · have h0 : z.1 x = 0 := hz x.1 hx
    rw [h0, zero_smul]
  · have := hF.subsingleton_stalk x.1 hx
    exact Subsingleton.elim _ _

end Sheaves

/-- `S = Sym_ℚ(ℚ ⊗ ℤ)`. -/
abbrev Sq := SymmetricAlgebra ℚ (ℚ ⊗[ℤ] ℤ)

/-- The one-point moment graph. -/
def pt : MomentGraph ℤ Unit Empty where
  order := inferInstance
  src := Empty.elim
  tgt := Empty.elim
  lt_tgt e := e.elim
  label := Empty.elim
  label_ne_zero e := e.elim

/-- The sheaf on `pt` with stalk `S`. -/
noncomputable def ptSheaf : pt.Sheaf.{0} ℚ where
  stalk _ := ModuleCat.of Sq Sq
  edgeModule e := e.elim
  label_smul e := e.elim
  restr _ e := e.elim

/-- The zero sheaf on `pt`. -/
noncomputable def zeroSheaf : pt.Sheaf.{0} ℚ where
  stalk _ := ModuleCat.of Sq PUnit
  edgeModule e := e.elim
  label_smul e := e.elim
  restr _ e := e.elim

/-- On the one-point graph, the sheaf with stalk `S` is `B(())` (the top vertex is exempt from the
projective-cover condition).
Catalogue: rt-def-z-module-b-global-sections-braden-macpherson-sheaf-sanity-2. -/
theorem ptSheaf_isBradenMacPherson : ptSheaf.IsBradenMacPherson () where
  subsingleton_stalk x h := (h (by cases x; exact le_rfl)).elim
  stalk_top := ⟨LinearEquiv.refl Sq Sq⟩
  surjective_upper e := e.elim
  ker_upper e := e.elim
  range_extensionMap x := by
    ext v
    have hv : v = 0 := funext fun e => e.1.elim
    rw [hv]
    exact iff_of_true (Submodule.zero_mem _) (Submodule.zero_mem _)
  free _ := Module.Free.self Sq
  ker_extensionMap x hx := absurd (Subsingleton.elim x ()) hx

/-- The zero sheaf is not `B(())`: `B(w)^w ≅ S ≠ 0`.
Catalogue: rt-def-z-module-b-global-sections-braden-macpherson-sheaf-sanity-3. -/
theorem zeroSheaf_not_isBradenMacPherson : ¬ zeroSheaf.IsBradenMacPherson () := fun h => by
  obtain ⟨f⟩ := h.stalk_top
  exact one_ne_zero (f.symm.injective (Subsingleton.elim (α := PUnit) (f.symm 1) (f.symm 0)))

section Generic

variable {T V W B : Type*} [CommRing T] [AddCommGroup V] [Module T V] [Group W]
  (ρ : Representation T W V) (r : B → W) (α : B → V)

/-- `X_T(∅) = S_T`.
Catalogue: rt-def-generically-graded-s-t-module-x-t-sanity-1. -/
theorem genericModule_nil (s : Fin 0 → B) : BottSamelson.genericModule ρ r α s = ⊤ := rfl

/-- `1 ∈ X_T(s)` for every `s` (the diagonal summand is kept at every step).
Catalogue: rt-def-generically-graded-s-t-module-x-t-sanity-2. -/
theorem one_mem_genericModule : ∀ {l : ℕ} (s : Fin l → B),
    (1 : (Fin l → Bool) → SymmetricAlgebra T V) ∈ BottSamelson.genericModule ρ r α s
  | 0, _ => Submodule.mem_top
  | _ + 1, s => Submodule.mem_sup_left ⟨1, one_mem_genericModule (Fin.init s), rfl⟩

/-- For `s = (s_1)`, `c^{α_1} = (ev(σ)(α_1))_σ ∈ X_T(s)`: the second summand is `c^{α_1}Δ(S_T)`,
the anti-invariant half, not the invariant `c^{α_1}Δ^-(S_T)`.
Catalogue: rt-def-generically-graded-s-t-module-x-t-sanity-3. -/
theorem rootVector_mem_genericModule (s : Fin 1 → B) :
    (fun σ => SymmetricAlgebra.ι T V (ρ (BottSamelson.subwordEval r s σ) (α (s (Fin.last 0)))))
      ∈ BottSamelson.genericModule ρ r α s := by
  refine Submodule.mem_sup_right ⟨1, Submodule.mem_top, funext fun σ => ?_⟩
  first
  | exact mul_one _
  | simp [LinearMap.mulLeft_apply, LinearMap.funLeft_apply, BottSamelson.weightCoord]

end Generic

section Matrices

open scoped Matrix

variable {n R : Type*} [Fintype n] [DecidableEq n] [CommRing R] (E : Matrix n n R) (d : n → R)

/-- `X E = (E⁻¹)ᵀ P`: the rows `w_i` of `(E⁻¹)ᵀ P` are `Σ_j x_ij v_j`.
Catalogue: rt-con-integral-matrix-x-comparing-bases-stalk-x-k-x-sanity-1. -/
theorem stalkComparison_mul (h : IsUnit E.det) :
    Matrix.stalkComparison E d * E = E⁻¹ᵀ * Matrix.diagonal d := by
  rw [Matrix.stalkComparison, Matrix.mul_assoc, Matrix.nonsing_inv_mul _ h, Matrix.mul_one]

/-- `X' = (det E)² X` when `det E` is a unit.
Catalogue: rt-con-integral-matrix-x-comparing-bases-stalk-x-k-x-sanity-2. -/
theorem stalkComparisonIntegral_eq (h : IsUnit E.det) :
    Matrix.stalkComparisonIntegral E d = E.det ^ 2 • Matrix.stalkComparison E d := by
  have hadj : E.adjugate = E.det • E⁻¹ := by
    rw [Matrix.inv_def, smul_smul, Ring.mul_inverse_cancel _ h, one_smul]
  rw [Matrix.stalkComparisonIntegral, Matrix.stalkComparison, hadj, Matrix.transpose_smul,
    Matrix.smul_mul, Matrix.mul_smul, Matrix.smul_mul, smul_smul, sq]

/-- For `E = 1`, `X = P`.
Catalogue: rt-con-integral-matrix-x-comparing-bases-stalk-x-k-x-sanity-3. -/
theorem stalkComparison_one : Matrix.stalkComparison (1 : Matrix n n R) d = Matrix.diagonal d := by
  simp [Matrix.stalkComparison]

end Matrices

end MomentGraphZModuleSanity
