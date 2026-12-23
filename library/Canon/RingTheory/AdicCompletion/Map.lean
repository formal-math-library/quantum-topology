import Mathlib.RingTheory.AdicCompletion.Algebra
import Mathlib.RingTheory.Localization.Basic

noncomputable section

universe u

namespace AdicCompletion

variable {B : Type u} [CommRing B] {S S' S'' : Type u} [CommRing S] [Algebra B S] [CommRing S']
  [Algebra B S'] [CommRing S''] [Algebra B S''] {I : Ideal S} {I' : Ideal S'} {I'' : Ideal S''}

/-- Reduction from level `n` to level `m ≤ n` of an adic completion is evaluation at level `m`.
See more: beilinson-drinfeld-hitchin, §2.8.1, unnumbered.
Catalogue: rt-con-ind-scheme-j-mer-meromorphic-jets-action-m. -/
theorem factor_evalₐ {m n : ℕ} (hmn : m ≤ n) (z : AdicCompletion I S) :
    Ideal.Quotient.factor (Ideal.pow_le_pow_right hmn) (AdicCompletion.evalₐ I n z) =
      AdicCompletion.evalₐ I m z := by
  rw [← AdicCompletion.factor_eval_eq_evalₐ I _ (le_of_eq (Ideal.mul_top _)),
    ← AdicCompletion.factor_eval_eq_evalₐ I _ (le_of_eq (Ideal.mul_top _)),
    AdicCompletion.eval_apply, AdicCompletion.eval_apply,
    ← AdicCompletion.transitionMap_comp_eval_apply I S hmn]
  obtain ⟨s, hs⟩ := Submodule.Quotient.mk_surjective _ (z.val n)
  rw [← hs]
  rfl

/-- Level `n` of `mapAlgHom`.
See more: beilinson-drinfeld-hitchin, §2.8.1, unnumbered.
Catalogue: rt-con-ind-scheme-j-mer-meromorphic-jets-action-m. -/
def mapAlgHomLevel (f : S →ₐ[B] S') (h : ∀ n, ∃ m, I ^ m ≤ (I' ^ n).comap f) (n : ℕ) :
    AdicCompletion I S →ₐ[B] S' ⧸ I' ^ n :=
  (Ideal.quotientMapₐ (I' ^ n) f (h n).choose_spec).comp
    (AdicCompletion.evalₐ I (h n).choose |>.restrictScalars B)

/-- The levels of `mapAlgHom` are compatible.
See more: beilinson-drinfeld-hitchin, §2.8.1, unnumbered.
Catalogue: rt-con-ind-scheme-j-mer-meromorphic-jets-action-m. -/
theorem mapAlgHomLevel_compat (f : S →ₐ[B] S') (h : ∀ n, ∃ m, I ^ m ≤ (I' ^ n).comap f)
    {m n : ℕ} (hle : m ≤ n) :
    (Ideal.Quotient.factorₐ B (Ideal.pow_le_pow_right hle)).comp (mapAlgHomLevel f h n) =
      mapAlgHomLevel f h m := by
  ext z
  obtain ⟨s, hs⟩ := Ideal.Quotient.mk_surjective
    (AdicCompletion.evalₐ I (max (h m).choose (h n).choose) z)
  have e₁ := factor_evalₐ (le_max_left (h m).choose (h n).choose) z
  have e₂ := factor_evalₐ (le_max_right (h m).choose (h n).choose) z
  rw [← hs, Ideal.Quotient.factor_mk] at e₁ e₂
  simp only [mapAlgHomLevel, AlgHom.coe_comp, Function.comp_apply,
    AlgHom.coe_restrictScalars', ← e₁, ← e₂, Ideal.quotient_map_mkₐ, Ideal.Quotient.mkₐ_eq_mk,
    Ideal.Quotient.factorₐ_apply, Ideal.Quotient.factor_mk]

/-- The map of adic completions induced by `f : S → S'` when every power of `I'` pulls back to
contain a power of `I` (continuity for the adic topologies).
See more: beilinson-drinfeld-hitchin, §2.8.1, unnumbered.
Catalogue: rt-con-ind-scheme-j-mer-meromorphic-jets-action-m. -/
def mapAlgHom (f : S →ₐ[B] S') (h : ∀ n, ∃ m, I ^ m ≤ (I' ^ n).comap f) :
    AdicCompletion I S →ₐ[B] AdicCompletion I' S' :=
  AdicCompletion.liftAlgHom I' (mapAlgHomLevel f h) (mapAlgHomLevel_compat f h)

/-- `mapAlgHom` at level `n`, computed from any level `m` with `I ^ m ↦ I' ^ n`.
See more: beilinson-drinfeld-hitchin, §2.8.1, unnumbered.
Catalogue: rt-con-ind-scheme-j-mer-meromorphic-jets-action-m. -/
theorem evalₐ_mapAlgHom (f : S →ₐ[B] S') (h : ∀ n, ∃ m, I ^ m ≤ (I' ^ n).comap f)
    (n m : ℕ) (hm : I ^ m ≤ (I' ^ n).comap f) (z : AdicCompletion I S) :
    AdicCompletion.evalₐ I' n (mapAlgHom f h z) =
      Ideal.quotientMapₐ (I' ^ n) f hm (AdicCompletion.evalₐ I m z) := by
  rw [mapAlgHom, AdicCompletion.evalₐ_liftAlgHom]
  obtain ⟨s, hs⟩ := Ideal.Quotient.mk_surjective (AdicCompletion.evalₐ I (max (h n).choose m) z)
  have e₁ := factor_evalₐ (le_max_left (h n).choose m) z
  have e₂ := factor_evalₐ (le_max_right (h n).choose m) z
  rw [← hs, Ideal.Quotient.factor_mk] at e₁ e₂
  simp only [mapAlgHomLevel, AlgHom.coe_comp, Function.comp_apply,
    AlgHom.coe_restrictScalars', ← e₁, ← e₂, Ideal.quotient_map_mkₐ, Ideal.Quotient.mkₐ_eq_mk]

/-- `mapAlgHom` extends `f`.
See more: beilinson-drinfeld-hitchin, §2.8.1, unnumbered.
Catalogue: rt-con-ind-scheme-j-mer-meromorphic-jets-action-m. -/
theorem mapAlgHom_of (f : S →ₐ[B] S') (h : ∀ n, ∃ m, I ^ m ≤ (I' ^ n).comap f) (s : S) :
    mapAlgHom f h (AdicCompletion.of I S s) = AdicCompletion.of I' S' (f s) :=
  AdicCompletion.ext_evalₐ fun n => by
    rw [evalₐ_mapAlgHom f h n _ (h n).choose_spec, AdicCompletion.evalₐ_of,
      AdicCompletion.evalₐ_of, Ideal.quotient_map_mkₐ, Ideal.Quotient.mkₐ_eq_mk]

/-- Continuity for the adic topologies is stable under composition.
See more: beilinson-drinfeld-hitchin, §2.8.1, unnumbered.
Catalogue: rt-con-ind-scheme-j-mer-meromorphic-jets-action-m. -/
theorem exists_pow_le_comap_comp {f : S →ₐ[B] S'} {g : S' →ₐ[B] S''}
    (hf : ∀ n, ∃ m, I ^ m ≤ (I' ^ n).comap f) (hg : ∀ n, ∃ m, I' ^ m ≤ (I'' ^ n).comap g) :
    ∀ n, ∃ m, I ^ m ≤ (I'' ^ n).comap (g.comp f) := fun n =>
  let ⟨m, hm⟩ := hg n
  let ⟨l, hl⟩ := hf m
  ⟨l, fun _ ha => hm (hl ha)⟩

/-- `mapAlgHom` depends only on the underlying map.
See more: beilinson-drinfeld-hitchin, §2.8.1, unnumbered.
Catalogue: rt-con-ind-scheme-j-mer-meromorphic-jets-action-m. -/
theorem mapAlgHom_congr {f f' : S →ₐ[B] S'} (hff' : ∀ s, f s = f' s)
    (h : ∀ n, ∃ m, I ^ m ≤ (I' ^ n).comap f) (h' : ∀ n, ∃ m, I ^ m ≤ (I' ^ n).comap f')
    (z : AdicCompletion I S) : mapAlgHom f h z = mapAlgHom f' h' z := by
  obtain rfl : f = f' := AlgHom.ext hff'
  rfl

/-- `mapAlgHom` is functorial.
See more: beilinson-drinfeld-hitchin, §2.8.1, unnumbered.
Catalogue: rt-con-ind-scheme-j-mer-meromorphic-jets-action-m. -/
theorem mapAlgHom_comp (f : S →ₐ[B] S') (g : S' →ₐ[B] S'')
    (hf : ∀ n, ∃ m, I ^ m ≤ (I' ^ n).comap f) (hg : ∀ n, ∃ m, I' ^ m ≤ (I'' ^ n).comap g)
    (z : AdicCompletion I S) :
    mapAlgHom g hg (mapAlgHom f hf z) = mapAlgHom (g.comp f) (exists_pow_le_comap_comp hf hg) z :=
  AdicCompletion.ext_evalₐ fun n => by
    obtain ⟨m, hm⟩ := hg n
    obtain ⟨l, hl⟩ := hf m
    rw [evalₐ_mapAlgHom g hg n m hm, evalₐ_mapAlgHom f hf m l hl,
      evalₐ_mapAlgHom (g.comp f) (exists_pow_le_comap_comp hf hg) n l fun _ ha => hm (hl ha)]
    obtain ⟨s, hs⟩ := Ideal.Quotient.mk_surjective (AdicCompletion.evalₐ I l z)
    rw [← hs]
    rfl

/-- `mapAlgHom` of the identity is the identity.
See more: beilinson-drinfeld-hitchin, §2.8.1, unnumbered.
Catalogue: rt-con-ind-scheme-j-mer-meromorphic-jets-action-m. -/
theorem mapAlgHom_id (h : ∀ n, ∃ m, I ^ m ≤ (I ^ n).comap (AlgHom.id B S))
    (z : AdicCompletion I S) : mapAlgHom (AlgHom.id B S) h z = z :=
  AdicCompletion.ext_evalₐ fun n => by
    rw [evalₐ_mapAlgHom _ h n n le_rfl]
    obtain ⟨s, hs⟩ := Ideal.Quotient.mk_surjective (AdicCompletion.evalₐ I n z)
    rw [← hs]
    rfl

/-- If every power of `I` maps onto an ideal containing a power of `I'`, and the ideal of the
completion generated by `a` contains a power of `I`, then the ideal generated by
`mapAlgHom f h a` contains a power of `I'`.
See more: beilinson-drinfeld-hitchin, §2.8.1, unnumbered.
Catalogue: rt-con-ind-scheme-j-mer-meromorphic-jets-action-m. -/
theorem exists_pow_le_span_mapAlgHom (f : S →ₐ[B] S') (h : ∀ n, ∃ m, I ^ m ≤ (I' ^ n).comap f)
    (hp : ∀ n, ∃ m, I' ^ m ≤ (I ^ n).map f) {a : AdicCompletion I S}
    (ha : ∃ n : ℕ, I.map (algebraMap S (AdicCompletion I S)) ^ n ≤ Ideal.span {a}) :
    ∃ m : ℕ, I'.map (algebraMap S' (AdicCompletion I' S')) ^ m ≤
      Ideal.span {mapAlgHom f h a} := by
  obtain ⟨n, hn⟩ := ha
  obtain ⟨m, hm⟩ := hp n
  refine ⟨m, ?_⟩
  have hc : (mapAlgHom f h : AdicCompletion I S →+* AdicCompletion I' S').comp
      (algebraMap S (AdicCompletion I S)) = (algebraMap S' (AdicCompletion I' S')).comp f :=
    RingHom.ext fun s => mapAlgHom_of f h s
  calc I'.map (algebraMap S' (AdicCompletion I' S')) ^ m
      = (I' ^ m).map (algebraMap S' (AdicCompletion I' S')) := (Ideal.map_pow _ _ _).symm
    _ ≤ ((I ^ n).map f).map (algebraMap S' (AdicCompletion I' S')) := Ideal.map_mono hm
    _ = (I.map (algebraMap S (AdicCompletion I S)) ^ n).map (mapAlgHom f h) := by
        change Ideal.map (algebraMap S' (AdicCompletion I' S')) (Ideal.map (f : S →+* S') _) =
          Ideal.map (mapAlgHom f h : AdicCompletion I S →+* AdicCompletion I' S') _
        rw [Ideal.map_map, ← Ideal.map_pow, Ideal.map_map, hc]
    _ ≤ (Ideal.span {a}).map (mapAlgHom f h) := Ideal.map_mono hn
    _ = Ideal.span {mapAlgHom f h a} := by rw [Ideal.map_span, Set.image_singleton]

/-- Two composites of `mapAlgHom` agree when the underlying composites agree pointwise.
See more: beilinson-drinfeld-hitchin, §2.8.6, unnumbered.
Catalogue: rt-con-action-j-mer-m. -/
theorem mapAlgHom_comp_comm {S₁ : Type u} [CommRing S₁] [Algebra B S₁] {I₁ : Ideal S₁}
    (f : S →ₐ[B] S') (g : S' →ₐ[B] S'') (f' : S →ₐ[B] S₁) (g' : S₁ →ₐ[B] S'')
    (hf : ∀ n, ∃ m, I ^ m ≤ (I' ^ n).comap f) (hg : ∀ n, ∃ m, I' ^ m ≤ (I'' ^ n).comap g)
    (hf' : ∀ n, ∃ m, I ^ m ≤ (I₁ ^ n).comap f') (hg' : ∀ n, ∃ m, I₁ ^ m ≤ (I'' ^ n).comap g')
    (h : ∀ s, g (f s) = g' (f' s)) (z : AdicCompletion I S) :
    mapAlgHom g hg (mapAlgHom f hf z) = mapAlgHom g' hg' (mapAlgHom f' hf' z) :=
  (mapAlgHom_comp f g hf hg z).trans ((mapAlgHom_congr h _ _ z).trans
    (mapAlgHom_comp f' g' hf' hg' z).symm)

end AdicCompletion

namespace Localization

variable {B : Type u} [CommRing B] {A A' A'' : Type u} [CommRing A] [Algebra B A] [CommRing A']
  [Algebra B A'] [CommRing A''] [Algebra B A''] {M : Submonoid A} {N : Submonoid A'}
  {N' : Submonoid A''}

/-- The map of localizations induced by `g` with `g(M) ⊆ N`, as a map of `B`-algebras.
See more: beilinson-drinfeld-hitchin, §2.8.1, unnumbered.
Catalogue: rt-con-ind-scheme-j-mer-meromorphic-jets-action-m. -/
def mapAlgHom (g : A →ₐ[B] A') (hg : M ≤ N.comap g) :
    Localization M →ₐ[B] Localization N :=
  { IsLocalization.map (Localization N) (g : A →+* A') hg with
    commutes' := fun b => by
      rw [IsScalarTower.algebraMap_apply B A (Localization M),
        IsScalarTower.algebraMap_apply B A' (Localization N)]
      exact (IsLocalization.map_eq hg _).trans (congrArg _ (g.commutes b)) }

/-- `mapAlgHom` is functorial.
See more: beilinson-drinfeld-hitchin, §2.8.1, unnumbered.
Catalogue: rt-con-ind-scheme-j-mer-meromorphic-jets-action-m. -/
theorem mapAlgHom_comp (g : A →ₐ[B] A') (g' : A' →ₐ[B] A'') (gg : A →ₐ[B] A'')
    (hg : M ≤ N.comap g) (hg' : N ≤ N'.comap g') (hgg : M ≤ N'.comap gg)
    (h : ∀ a, g' (g a) = gg a) (z : Localization M) :
    mapAlgHom g' hg' (mapAlgHom g hg z) = mapAlgHom gg hgg z := by
  obtain rfl : g'.comp g = gg := AlgHom.ext h
  exact IsLocalization.map_map (S := Localization M) (Q := Localization N)
    (g := (g : A →+* A')) (l := (g' : A' →+* A'')) hg hg' z

/-- `mapAlgHom` of a pointwise identity is the identity.
See more: beilinson-drinfeld-hitchin, §2.8.1, unnumbered.
Catalogue: rt-con-ind-scheme-j-mer-meromorphic-jets-action-m. -/
theorem mapAlgHom_eq_self (g : A →ₐ[B] A) (hg : M ≤ M.comap g) (h : ∀ a, g a = a)
    (z : Localization M) : mapAlgHom g hg z = z := by
  obtain rfl : g = AlgHom.id B A := AlgHom.ext h
  exact IsLocalization.map_id z

/-- Two composites of `mapAlgHom` agree when the underlying composites agree pointwise.
See more: beilinson-drinfeld-hitchin, §2.8.6, unnumbered.
Catalogue: rt-con-action-j-mer-m. -/
theorem mapAlgHom_comp_comm {A₁ : Type u} [CommRing A₁] [Algebra B A₁] {N₁ : Submonoid A₁}
    (g : A →ₐ[B] A') (g' : A' →ₐ[B] A'') (f : A →ₐ[B] A₁) (f' : A₁ →ₐ[B] A'')
    (hg : M ≤ N.comap g) (hg' : N ≤ N'.comap g') (hf : M ≤ N₁.comap f) (hf' : N₁ ≤ N'.comap f')
    (h : ∀ a, g' (g a) = f' (f a)) (z : Localization M) :
    mapAlgHom g' hg' (mapAlgHom g hg z) = mapAlgHom f' hf' (mapAlgHom f hf z) :=
  (mapAlgHom_comp g g' (g'.comp g) hg hg' (fun _ ha => hg' (hg ha)) (fun _ => rfl) z).trans
    (mapAlgHom_comp f f' (g'.comp g) hf hf' _ (fun a => (h a).symm) z).symm

end Localization
