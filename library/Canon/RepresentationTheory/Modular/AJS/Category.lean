import Canon.RepresentationTheory.Modular.AJS.GradedModule
import Canon.RepresentationTheory.Modular.AJS.Alcove
import Canon.RepresentationTheory.Modular.TwistedModule
import Canon.RepresentationTheory.Modular.QuantumGroup.Triangular
import Canon.RepresentationTheory.Modular.ProjectiveCover
import Mathlib.GroupTheory.Coxeter.Basic
import Mathlib.LinearAlgebra.SymmetricAlgebra.Basic

noncomputable section

open CategoryTheory CategoryTheory.Limits

universe w

namespace DeformedWeightModule

variable {k V U0 X : Type*} {A : Type w} [CommRing k] [Ring V] [Algebra k V] [Ring U0]
  [Algebra k U0] [CommRing A] [Algebra k A] [AddCommGroup X] [DecidableEq X] {𝒱 : X → Submodule k V}
  {ι0 : U0 →ₐ[k] V} {τ : X → U0 →ₐ[k] U0} {π : U0 →ₐ[k] A}

/-- The two carriers of `C_A` agree: a `DeformedWeightModule` (where `Z_A(λ)` lives) is an object
of `WeightModuleCat` with the same data (`c ∈ k` acts alike through `U` and `A` by 2.3(D) on
each `M_ν`), and a morphism is the same map.
See more: Andersen–Jantzen–Soergel, Astérisque 220, §2.3, p. 20.
Catalogue: rt-def-category-c. -/
def toWeightModuleCat :
    DeformedWeightModule.{w} 𝒱 ι0 τ π ⥤ WeightModuleCat.{w} 𝒱 ι0 τ π where
  obj M :=
    { carrier := M.carrier
      algebraMap_smul := fun c m => by
        have hm : m ∈ ⨆ ν, M.grading ν :=
          (DirectSum.Decomposition.isInternal M.grading).submodule_iSup_eq_top ▸ Submodule.mem_top
        refine Submodule.iSup_induction _ (motive := fun m => algebraMap k V c • m =
          algebraMap k A c • m) hm (fun ν m hm => ?_) (by rw [smul_zero, smul_zero])
          (fun _ _ h1 h2 => by rw [smul_add, smul_add, h1, h2])
        rw [← ι0.commutes, M.weight _ hm, AlgHom.commutes, AlgHom.commutes]
      grading := M.grading
      iSupIndep_grading := (DirectSum.Decomposition.isInternal M.grading).submodule_iSupIndep
      iSup_grading_eq_top :=
        (DirectSum.Decomposition.isInternal M.grading).submodule_iSup_eq_top
      smul_mem := fun _ _ _ hu _ hm => by rw [add_comm]; exact M.smul_mem hu hm
      weight_smul := fun _ _ hm s => M.weight s hm }
  map f := ⟨f.hom, f.map_smulA, f.map_grading⟩
  map_id _ := rfl
  map_comp _ _ := rfl

end DeformedWeightModule

namespace WeightModuleCat

variable {k t X : Type*} [CommRing k] [AddCommGroup t] [Module k t] [AddCommGroup X]

/-- The automorphism `ν̃` of `U⁰ = S(t_k)` of the Introduction: `H ↦ H + ν(H)` for `H ∈ t_k`,
where `d ν ∈ t_k^*` is the differential of `ν ∈ X`.
See more: Andersen–Jantzen–Soergel, Astérisque 220, Introduction, unnumbered, p. 7.
Catalogue: rt-def-category-c. -/
def torusShift (d : X →+ Module.Dual k t) (ν : X) :
    SymmetricAlgebra k t →ₐ[k] SymmetricAlgebra k t :=
  SymmetricAlgebra.lift (SymmetricAlgebra.ι k t + Algebra.linearMap k _ ∘ₗ d ν)

/-- The category `C_A` of the Introduction, `A` a commutative `S(t_k)`-algebra via `π`: `A`-modules
`M = ⊕_ν M_ν` with a `U`-action (`U = B`, e.g. `U(g_k)` modulo the `E_α^p`), finite over `A`,
`U_α M_ν ⊆ M_{ν+α}`, and `H ∈ t_k` acting on `M_ν` by `π(H + ν(H))`; for `A = k` and `π` the
augmentation `SymmetricAlgebra.algebraMapInv` (`H ↦ 0`) this is `C_k`, the `g_k`-`T_k`-modules.
See more: Andersen–Jantzen–Soergel, Astérisque 220, Introduction, unnumbered, p. 7.
Catalogue: rt-def-category-c. -/
abbrev _root_.DeformedRestrictedModuleCat {B : Type*} {A : Type w} [Ring B] [Algebra k B]
    [CommRing A] [Algebra k A] (𝒜 : X → Submodule k B) (j : SymmetricAlgebra k t →ₐ[k] B)
    (d : X →+ Module.Dual k t) (π : SymmetricAlgebra k t →ₐ[k] A) :=
  WeightModuleCat.{w} 𝒜 j (torusShift d) π

variable {k B U₀ X : Type*} {A : Type w} [CommRing k] [Ring B] [Algebra k B] [Ring U₀]
  [Algebra k U₀] [CommRing A] [Algebra k A] [AddCommGroup X] {𝒜 : X → Submodule k B}
  {j : U₀ →ₐ[k] B} {τ : X → U₀ →ₐ[k] U₀} {π : U₀ →ₐ[k] A}

/-- The `A`-linear map underlying a morphism of `C_A` (to which §6.6 applies `jantzenFiltration`).
See more: Andersen–Jantzen–Soergel, Astérisque 220, §6.6, prose and equations (1)-(2), p. 62.
Catalogue: rt-con-jantzen-filtration. -/
def Hom.linearMapA {M N : WeightModuleCat.{w} 𝒜 j τ π} (f : M ⟶ N) :
    M.carrier →ₗ[A] N.carrier where
  toFun := f.hom
  map_add' := f.hom.map_add
  map_smul' := f.map_smul_A

section Quotient

variable (M : WeightModuleCat.{w} 𝒜 j τ π) (N : Submodule A M.carrier)
  (hN : ∀ b : B, ∀ m ∈ N, b • m ∈ N)

/-- `U` acting on `M / N` for a `U`-stable `A`-submodule `N`: `u (m + N) = u m + N`.
See more: Andersen–Jantzen–Soergel, Astérisque 220, §3.6, p. 32.
Catalogue: rt-def-subcategory-c-truncation-functors-o. -/
def quotientAction : B →+* Module.End A (M.carrier ⧸ N) where
  toFun b := N.mapQ N (Module.toModuleEnd A (S := B) M.carrier b) (hN b)
  map_one' := by ext; simp
  map_mul' _ _ := by ext; simp [mul_smul]
  map_zero' := by ext; simp
  map_add' _ _ := by ext; simp [add_smul]

/-- The quotient `M / N` in `C_A` of `M` by a `U`-stable, graded (`N = ⊕_μ N ∩ M_μ`) `A`-submodule
`N`: `U` acts on cosets and `(M / N)_μ` is the image of `M_μ`.
See more: Andersen–Jantzen–Soergel, Astérisque 220, §3.6, p. 32.
Catalogue: rt-def-subcategory-c-truncation-functors-o. -/
def quotient (hgr : N ≤ ⨆ μ, N ⊓ M.grading μ) : WeightModuleCat.{w} 𝒜 j τ π where
  carrier := M.carrier ⧸ N
  isModule := Module.compHom _ (quotientAction M N hN)
  smulCommClass := @SMulCommClass.mk B A (M.carrier ⧸ N) ⟨fun b q => quotientAction M N hN b q⟩
    _ fun b a q => (quotientAction M N hN b).map_smul a q
  algebraMap_smul c q := Submodule.Quotient.induction_on N q fun m =>
    (congrArg N.mkQ (M.algebraMap_smul c m) :)
  grading μ := (M.grading μ).map N.mkQ
  iSupIndep_grading μ := by
    simp_rw [← Submodule.map_iSup]
    refine Submodule.disjoint_def.2 fun q hq hq' => ?_
    obtain ⟨m, hm, rfl⟩ := Submodule.mem_map.1 hq
    obtain ⟨m', hm', he⟩ := Submodule.mem_map.1 hq'
    have hd : m - m' ∈ N := (Submodule.Quotient.eq N).1 he.symm
    obtain ⟨n, hn, r, hr, hnr⟩ := Submodule.mem_sup.1
      ((iSup_split_single (fun μ => N ⊓ M.grading μ) μ).le (hgr hd))
    have hr' : m - n = m' + r := by rw [eq_sub_of_add_eq' hnr]; abel
    have hle : (⨆ (ν) (_ : ν ≠ μ), N ⊓ M.grading ν) ≤ ⨆ (ν) (_ : ν ≠ μ), M.grading ν :=
      iSup₂_mono fun _ _ => inf_le_right
    have h0 : m - n = 0 := Submodule.disjoint_def.1 (M.iSupIndep_grading μ) _
      (sub_mem hm (Submodule.mem_inf.1 hn).2) (hr' ▸ add_mem hm' (hle hr))
    rw [Submodule.mkQ_apply, Submodule.Quotient.mk_eq_zero, sub_eq_zero.1 h0]
    exact (Submodule.mem_inf.1 hn).1
  iSup_grading_eq_top := by
    rw [← Submodule.map_iSup, M.iSup_grading_eq_top, Submodule.map_top, Submodule.range_mkQ]
  smul_mem μ ν u hu q hq := by
    obtain ⟨m, hm, rfl⟩ := Submodule.mem_map.1 hq
    exact Submodule.mem_map.2 ⟨u • m, M.smul_mem μ ν u hu m hm, rfl⟩
  weight_smul μ q hq s := by
    obtain ⟨m, hm, rfl⟩ := Submodule.mem_map.1 hq
    exact (congrArg N.mkQ (M.weight_smul μ m hm s) :)

variable {M N hN} {M' : WeightModuleCat.{w} 𝒜 j τ π} {N' : Submodule A M'.carrier}
  {hN' : ∀ b : B, ∀ m ∈ N', b • m ∈ N'}

/-- The morphism `M / N ⟶ M' / N'` induced by `f : M ⟶ M'` with `f(N) ⊆ N'`.
See more: Andersen–Jantzen–Soergel, Astérisque 220, §3.6, p. 32.
Catalogue: rt-def-subcategory-c-truncation-functors-o. -/
def quotientMap (hgr : N ≤ ⨆ μ, N ⊓ M.grading μ) (hgr' : N' ≤ ⨆ μ, N' ⊓ M'.grading μ)
    (f : M ⟶ M') (hf : N ≤ N'.comap (Hom.linearMapA f)) :
    quotient M N hN hgr ⟶ quotient M' N' hN' hgr' :=
  ⟨{ toFun := N.mapQ N' (Hom.linearMapA f) hf
     map_add' := map_add _
     map_smul' := fun b q => Submodule.Quotient.induction_on N q fun m =>
       (congrArg N'.mkQ (f.hom.map_smul b m) :) },
    fun a q => map_smul (N.mapQ N' (Hom.linearMapA f) hf) a q,
    fun μ q hq => by
      obtain ⟨m, hm, rfl⟩ := hq
      exact ⟨f.hom m, f.map_grading μ m hm, rfl⟩⟩

end Quotient

section Truncation

variable [LE X]

/-- `C_A(<ν)` (also `C'_A(<ν)` for `C'_A`): the modules with `M_μ ≠ 0 → μ ≤ ν`; the full
subcategory is `(IsBoundedBy ν).FullSubcategory`.
See more: Andersen–Jantzen–Soergel, Astérisque 220, §3.6, p. 32.
Catalogue: rt-def-subcategory-c-truncation-functors-o. -/
def IsBoundedBy (ν : X) : ObjectProperty (WeightModuleCat.{w} 𝒜 j τ π) :=
  fun M => ∀ μ, M.grading μ ≠ ⊥ → μ ≤ ν

/-- `O^ν M`: the `U`-submodule generated by the `M_μ` with `μ ≰ ν`, the smallest submodule with
quotient in `C_A(<ν)`.
See more: Andersen–Jantzen–Soergel, Astérisque 220, §3.6, p. 32.
Catalogue: rt-def-subcategory-c-truncation-functors-o. -/
def truncationKernel (ν : X) (M : WeightModuleCat.{w} 𝒜 j τ π) : Submodule B M.carrier :=
  Submodule.span B (⋃ μ, ⋃ (_ : ¬ μ ≤ ν), (M.grading μ : Set M.carrier))

/-- `Γ^ν M = M / O^ν M`, an object of `C_A(<ν)` (`truncationFunctor`). `h𝒜`: `U = Σ_ν U_ν`
(AJS 1.1), so that `O^ν M` (an `A`-stable `U`-span) is graded.
See more: Andersen–Jantzen–Soergel, Astérisque 220, §3.6, p. 32.
Catalogue: rt-def-subcategory-c-truncation-functors-o. -/
def truncation (h𝒜 : ⨆ ν, 𝒜 ν = ⊤) (ν : X) (M : WeightModuleCat.{w} 𝒜 j τ π) :
    WeightModuleCat.{w} 𝒜 j τ π :=
  letI NA : Submodule A M.carrier :=
    { toAddSubmonoid := (truncationKernel ν M).toAddSubmonoid
      smul_mem' := fun a m hm => Submodule.span_induction
        (p := fun x _ => a • x ∈ truncationKernel ν M)
        (fun x hx => by
          obtain ⟨μ, hμ, hx⟩ := Set.mem_iUnion₂.1 hx
          exact Submodule.subset_span
            (Set.mem_iUnion₂.2 ⟨μ, hμ, (M.grading μ).smul_mem a hx⟩))
        (by rw [smul_zero]; exact zero_mem _)
        (fun _ _ _ _ hx hy => by rw [smul_add]; exact add_mem hx hy)
        (fun b x _ hx => by rw [← smul_comm b a x]; exact Submodule.smul_mem _ b hx) hm }
  quotient M NA (fun b _ hm => Submodule.smul_mem (truncationKernel ν M) b hm) fun m hm =>
    Submodule.span_induction (p := fun x _ => x ∈ ⨆ μ, NA ⊓ M.grading μ)
      (fun x hx => by
        obtain ⟨μ, _, hx'⟩ := Set.mem_iUnion₂.1 hx
        exact Submodule.mem_iSup_of_mem μ
          (Submodule.mem_inf.2 ⟨(Submodule.subset_span hx : x ∈ truncationKernel ν M), hx'⟩))
      (zero_mem _) (fun _ _ _ _ => add_mem)
      (fun b x _ hx => by
        refine Submodule.iSup_induction _ (motive := fun y => b • y ∈ ⨆ μ, NA ⊓ M.grading μ)
          hx (fun μ y hy => ?_) (by rw [smul_zero]; exact zero_mem _)
          (fun _ _ h1 h2 => by rw [smul_add]; exact add_mem h1 h2)
        have hb : b ∈ ⨆ ν, 𝒜 ν := h𝒜 ▸ Submodule.mem_top
        refine Submodule.iSup_induction _ (motive := fun c => c • y ∈ ⨆ μ, NA ⊓ M.grading μ)
          hb (fun ν' c hc => ?_) (by rw [zero_smul]; exact zero_mem _)
          (fun _ _ h1 h2 => by rw [add_smul]; exact add_mem h1 h2)
        obtain ⟨hyN, hyM⟩ := Submodule.mem_inf.1 hy
        exact Submodule.mem_iSup_of_mem (μ + ν') (Submodule.mem_inf.2
          ⟨Submodule.smul_mem (truncationKernel ν M) c hyN, M.smul_mem μ ν' c hc y hyM⟩)) hm

/-- The truncation functor `Γ^ν : C_A ⥤ C_A(<ν)`, `M ↦ M / O^ν M`; a morphism `f` goes to the map
induced on the quotients (`f(O^ν M) ⊆ O^ν N`).
See more: Andersen–Jantzen–Soergel, Astérisque 220, §3.6, p. 32.
Catalogue: rt-def-subcategory-c-truncation-functors-o. -/
def truncationFunctor (h𝒜 : ⨆ ν, 𝒜 ν = ⊤) (ν : X) :
    WeightModuleCat.{w} 𝒜 j τ π ⥤
      (IsBoundedBy ν : ObjectProperty (WeightModuleCat.{w} 𝒜 j τ π)).FullSubcategory :=
  ObjectProperty.lift _
    { obj := truncation h𝒜 ν
      map := fun {M M'} f => quotientMap _ _ f fun m hm =>
        (Submodule.span_le (p := (truncationKernel ν M').comap f.hom)).2 (fun x hx => by
          obtain ⟨μ, hμ, hx⟩ := Set.mem_iUnion₂.1 hx
          exact Submodule.subset_span (Set.mem_iUnion₂.2 ⟨μ, hμ, f.map_grading μ x hx⟩)) hm
      map_id := fun M => Hom.ext (LinearMap.ext fun q =>
        Submodule.Quotient.induction_on _ q fun _ => rfl)
      map_comp := fun _ _ => Hom.ext (LinearMap.ext fun q =>
        Submodule.Quotient.induction_on _ q fun _ => rfl) }
    fun M μ hμ => by
      by_contra hν
      refine hμ (eq_bot_iff.2 (Submodule.map_le_iff_le_comap.2 fun m hm =>
        (Submodule.mem_bot A).2 ((Submodule.Quotient.mk_eq_zero _).2 ?_)))
      exact (Submodule.subset_span (Set.mem_iUnion₂.2 ⟨μ, hν, hm⟩) : m ∈ truncationKernel ν M)

/-- `O'_ν M` for `M` in `C'_A`: the sum of the weight spaces `M_μ` with `μ ≰ ν`.
See more: Andersen–Jantzen–Soergel, Astérisque 220, §3.9, p. 33.
Catalogue: rt-def-analogous-truncation-category-c-functor-c. -/
def borelTruncationKernel (ν : X) (M : WeightModuleCat.{w} 𝒜 j τ π) : Submodule A M.carrier :=
  ⨆ μ, ⨆ (_ : ¬ μ ≤ ν), M.grading μ

end Truncation

section BorelTruncation

variable [Preorder X] [AddLeftMono X]

/-- `Γ'^ν M = M / O'_ν M` in `C'_A(<ν)`: `h𝒜` (`U = Σ_ν U_ν`) and `hpos` (`U_ν ≠ 0 → ν ≥ 0`, as
for `U = U⁰U⁺`, i.e. `M` in `C'_A`) make `O'_ν M` a `U`-submodule.
See more: Andersen–Jantzen–Soergel, Astérisque 220, §3.9, p. 33.
Catalogue: rt-def-analogous-truncation-category-c-functor-c. -/
def borelTruncation (h𝒜 : ⨆ ν, 𝒜 ν = ⊤) (hpos : ∀ ν', 𝒜 ν' ≠ ⊥ → 0 ≤ ν') (ν : X)
    (M : WeightModuleCat.{w} 𝒜 j τ π) : WeightModuleCat.{w} 𝒜 j τ π :=
  quotient M (borelTruncationKernel ν M)
    (fun b m hm => by
      have hb : b ∈ ⨆ ν, 𝒜 ν := h𝒜 ▸ Submodule.mem_top
      refine Submodule.iSup_induction _ (motive := fun c => c • m ∈ borelTruncationKernel ν M)
        hb (fun ν' c hc => ?_) (by rw [zero_smul]; exact zero_mem _)
        (fun _ _ h1 h2 => by rw [add_smul]; exact add_mem h1 h2)
      refine Submodule.iSup_induction _ (motive := fun x => c • x ∈ borelTruncationKernel ν M)
        hm (fun μ x hx => ?_) (by rw [smul_zero]; exact zero_mem _)
        (fun _ _ h1 h2 => by rw [smul_add]; exact add_mem h1 h2)
      refine Submodule.iSup_induction _ (motive := fun y => c • y ∈ borelTruncationKernel ν M)
        hx (fun hμ y hy => ?_) (by rw [smul_zero]; exact zero_mem _)
        (fun _ _ h1 h2 => by rw [smul_add]; exact add_mem h1 h2)
      by_cases h0 : 𝒜 ν' = ⊥
      · rw [h0, Submodule.mem_bot] at hc
        rw [hc, zero_smul]; exact zero_mem _
      · refine (le_iSup₂_of_le (μ + ν') (fun h => hμ ?_) le_rfl :
          M.grading (μ + ν') ≤ borelTruncationKernel ν M) (M.smul_mem μ ν' c hc y hy)
        exact (le_add_of_nonneg_right (hpos ν' h0)).trans h)
    (iSup₂_le fun μ hμ => le_iSup_of_le μ (le_inf (le_iSup₂_of_le μ hμ le_rfl) le_rfl))

/-- The truncation functor `Γ'^ν : C'_A ⥤ C'_A(<ν)`, `M ↦ M / O'_ν M`; a morphism `f` goes to the
map induced on the quotients (`f(O'_ν M) ⊆ O'_ν N`).
See more: Andersen–Jantzen–Soergel, Astérisque 220, §3.9, p. 33.
Catalogue: rt-def-analogous-truncation-category-c-functor-c. -/
def borelTruncationFunctor (h𝒜 : ⨆ ν, 𝒜 ν = ⊤) (hpos : ∀ ν', 𝒜 ν' ≠ ⊥ → 0 ≤ ν') (ν : X) :
    WeightModuleCat.{w} 𝒜 j τ π ⥤
      (IsBoundedBy ν : ObjectProperty (WeightModuleCat.{w} 𝒜 j τ π)).FullSubcategory :=
  ObjectProperty.lift _
    { obj := borelTruncation h𝒜 hpos ν
      map := fun {_ M'} f => quotientMap _ _ f (iSup₂_le fun μ hμ =>
        Submodule.map_le_iff_le_comap.1 (le_trans (Submodule.map_le_iff_le_comap.2 fun m hm =>
          f.map_grading μ m hm) (le_iSup₂_of_le μ hμ le_rfl :
            M'.grading μ ≤ borelTruncationKernel ν M')))
      map_id := fun _ => Hom.ext (LinearMap.ext fun q =>
        Submodule.Quotient.induction_on _ q fun _ => rfl)
      map_comp := fun _ _ => Hom.ext (LinearMap.ext fun q =>
        Submodule.Quotient.induction_on _ q fun _ => rfl) }
    fun M μ hμ => by
      by_contra hν
      exact hμ (eq_bot_iff.2 (Submodule.map_le_iff_le_comap.2 fun m hm =>
        (Submodule.mem_bot A).2 ((Submodule.Quotient.mk_eq_zero _).2
          ((le_iSup₂_of_le μ hν le_rfl : M.grading μ ≤ borelTruncationKernel ν M) hm))))

end BorelTruncation

/-- `A[λ]`: `A` with the structure map `π ∘ (-λ)~`.
See more: Andersen–Jantzen–Soergel, Astérisque 220, §4.2, p. 36.
Catalogue: rt-con-weight-twist-functor-m-m-twisted-algebra. -/
def weightTwistStructure (π : U₀ →ₐ[k] A) (τ : X → U₀ →ₐ[k] U₀) (η : X) : U₀ →ₐ[k] A :=
  π.comp (τ (-η))

/-- `M[λ]` in `C_{A[λ]}`: the `U ⊗ A`-module `M` with `M[λ]_μ = M_{μ-λ}`; `hτ` is
`(μ + ν)~ = μ̃ ∘ ν̃` (AJS 2.1).
See more: Andersen–Jantzen–Soergel, Astérisque 220, §4.2, p. 36.
Catalogue: rt-con-weight-twist-functor-m-m-twisted-algebra. -/
def weightTwist (hτ : ∀ μ ν s, τ (μ + ν) s = τ μ (τ ν s)) (η : X)
    (M : WeightModuleCat.{w} 𝒜 j τ π) : WeightModuleCat.{w} 𝒜 j τ (weightTwistStructure π τ η) where
  carrier := M.carrier
  algebraMap_smul := M.algebraMap_smul
  grading μ := M.grading (μ - η)
  iSupIndep_grading := M.iSupIndep_grading.comp sub_left_injective
  iSup_grading_eq_top := ((Equiv.subRight η).iSup_comp (g := M.grading)).trans M.iSup_grading_eq_top
  smul_mem μ ν u hu m hm := by
    rw [add_sub_right_comm]; exact M.smul_mem (μ - η) ν u hu m hm
  weight_smul μ m hm s := by
    rw [M.weight_smul (μ - η) m hm s, weightTwistStructure, AlgHom.comp_apply, ← hτ,
      neg_add_eq_sub]

/-- The weight-twist functor `M ↦ M[λ]`, `C_A ⥤ C_{A[λ]}`; a morphism goes to the same map.
See more: Andersen–Jantzen–Soergel, Astérisque 220, §4.2, p. 36.
Catalogue: rt-con-weight-twist-functor-m-m-twisted-algebra. -/
def weightTwistFunctor (hτ : ∀ μ ν s, τ (μ + ν) s = τ μ (τ ν s)) (η : X) :
    WeightModuleCat.{w} 𝒜 j τ π ⥤ WeightModuleCat.{w} 𝒜 j τ (weightTwistStructure π τ η) where
  obj M := weightTwist hτ η M
  map f := Hom.mk f.hom f.map_smul_A fun μ => f.map_grading (μ - η)
  map_id _ := rfl
  map_comp _ _ := rfl

end WeightModuleCat

namespace CategoryTheory

/-- A `Z`-filtration of `M`: `0 = M_0 ⊂ M_1 ⊂ ⋯ ⊂ M_r ≅ M` (monomorphisms `M_i ⟶ M_{i+1}`)
with `M_{i+1}/M_i ≅ Z(λ_i)` (a cokernel); in `C_A` with `Z = Z_A`, AJS's `Z`-filtration.
See more: Andersen–Jantzen–Soergel, Astérisque 220, §2.12, p. 26.
Catalogue: rt-def-z-filtration-module-c. -/
structure ZFiltration {C X : Type*} [Category C] [HasZeroMorphisms C] (Z : X → C) (M : C) where
  /-- The length `r` and the steps `M_0, …, M_r`. -/
  length : ℕ
  step : Fin (length + 1) → C
  /-- `M_0 = 0`. -/
  isZero_step_zero : IsZero (step 0)
  /-- `M_r ≅ M`. -/
  stepLastIso : step (Fin.last length) ≅ M
  /-- The inclusions `M_i ⊂ M_{i+1}`. -/
  incl : ∀ i : Fin length, step i.castSucc ⟶ step i.succ
  /-- The inclusions are monomorphisms. -/
  mono_incl : ∀ i, Mono (incl i)
  /-- The weights `λ_i` and the quotient maps `M_{i+1} → Z(λ_i)`. -/
  weight : Fin length → X
  proj : ∀ i, step i.succ ⟶ Z (weight i)
  /-- `M_i ⟶ M_{i+1} ⟶ Z(λ_i)` is zero. -/
  incl_proj : ∀ i, incl i ≫ proj i = 0
  /-- `Z(λ_i)` is the cokernel of `M_i ⟶ M_{i+1}`. -/
  isColimit : ∀ i, IsColimit (CokernelCofork.ofπ (proj i) (incl_proj i))

end CategoryTheory

namespace LinearMap

variable {A M N : Type*} [CommRing A] [AddCommGroup M] [Module A M] [AddCommGroup N] [Module A N]

/-- `Z_A(μ)^j = {v : φ(v) ∈ X^j Z_A^{w₀}(μ - 2(p-1)ρ)}`, for `φ` (§6.1) and `x = X` the
indeterminate.
See more: Andersen–Jantzen–Soergel, Astérisque 220, §6.6, prose and equations (1)-(2), p. 62.
Catalogue: rt-con-jantzen-filtration. -/
def jantzenFiltration (φ : M →ₗ[A] N) (x : A) (j : ℕ) : Submodule A M :=
  (Ideal.span {x} ^ j • (⊤ : Submodule A N)).comap φ

/-- `Z_F(μ)^j`: the image of `Z_A(μ)^j` in `Z_A(μ)/X Z_A(μ) ≅ Z_F(μ)` (`F = A/X`).
See more: Andersen–Jantzen–Soergel, Astérisque 220, §6.6, prose and equations (1)-(2), p. 62.
Catalogue: rt-con-jantzen-filtration. -/
def jantzenFiltrationMod (φ : M →ₗ[A] N) (x : A) (j : ℕ) :
    Submodule A (M ⧸ Ideal.span {x} • (⊤ : Submodule A M)) :=
  (φ.jantzenFiltration x j).map (Submodule.mkQ _)

end LinearMap

namespace CoxeterSystem

/-- `φ = φ_r ∘ ⋯ ∘ φ_1 : obj x ⟶ obj (x s_1 ⋯ s_r)` for a word `s_1 ⋯ s_r` (reduced, for
`x⁻¹w`, in §5.13), `φ_i = φ x_i s_i`, `x_i = x s_1 ⋯ s_{i-1}`; `obj w = Z_A^w(μ(w))`.
See more: Andersen–Jantzen–Soergel, Astérisque 220, §5.13, equations (1)-(2), p. 55.
Catalogue: rt-con-composite-homomorphism-z-z-along-reduced-decomposition. -/
def wordComposite {ι W C : Type*} [Group W] {Mx : CoxeterMatrix ι} (cs : CoxeterSystem Mx W)
    [Category C] (obj : W → C) (φ : ∀ w i, obj w ⟶ obj (w * cs.simple i)) :
    ∀ (x : W) (ω : List ι), obj x ⟶ obj (x * cs.wordProd ω)
  | x, [] => eqToHom (by rw [cs.wordProd_nil, mul_one])
  | x, i :: ω => φ x i ≫ wordComposite cs obj φ (x * cs.simple i) ω ≫
      eqToHom (by rw [cs.wordProd_cons, mul_assoc])

/-- `φ : Z_A(μ) → Z_A^{w₀}(μ - 2(p-1)ρ)` of §6.1: `wordComposite` from `x = 1` along a (reduced)
word `ω` for `w₀`, followed by the identification `e` of `Z_A^{w₀}(μ(w₀))`.
See more: Andersen–Jantzen–Soergel, Astérisque 220, §6.1, prose, p. 59.
Catalogue: rt-con-chain-maps-i-their-composition-built-reduced-decomposition-w. -/
def longestWordComposite {ι W C : Type*} [Group W] {Mx : CoxeterMatrix ι}
    (cs : CoxeterSystem Mx W) [Category C] (obj : W → C)
    (φ : ∀ w i, obj w ⟶ obj (w * cs.simple i)) (ω : List ι) {Y : C}
    (e : obj (cs.wordProd ω) ≅ Y) : obj 1 ⟶ Y :=
  cs.wordComposite obj φ 1 ω ≫ eqToHom (by rw [one_mul]) ≫ e.hom

end CoxeterSystem
