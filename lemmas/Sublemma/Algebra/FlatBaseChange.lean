module

public import Mathlib.Algebra.Category.ModuleCat.Projective
public import Mathlib.CategoryTheory.Monoidal.Tor
public import Mathlib.RingTheory.Flat.CategoryTheory
public import Mathlib.RingTheory.Ideal.GoingDown
public import Mathlib.RingTheory.Kaehler.JacobiZariski
public import Mathlib.RingTheory.KrullDimension.Module
public import Mathlib.RingTheory.LocalRing.Length

@[expose] public section

namespace Sublemma.Algebra

open CategoryTheory Limits MonoidalCategory TensorProduct IsLocalRing

universe u v

/-- Flat extension of scalars commutes with Tor in every degree. -/
theorem flat_baseChange_tor_iso
    (A : Type v) [CommRing A] (R : Type (max u v)) [CommRing R] [Algebra A R] [Module.Flat A R]
    (M₀ N₀ : Type v) [AddCommGroup M₀] [Module A M₀] [AddCommGroup N₀] [Module A N₀]
    (i : ℕ) :
    Nonempty
      ((R ⊗[A] (((Tor (ModuleCat.{v} A) i).obj (ModuleCat.of A M₀)).obj (ModuleCat.of A N₀))) ≃ₗ[R]
        (((Tor (ModuleCat.{max u v} R) i).obj (ModuleCat.of R (R ⊗[A] M₀))).obj
          (ModuleCat.of R (R ⊗[A] N₀)))) := by
  let F : ModuleCat.{v} A ⥤ ModuleCat.{max u v} R := {
    obj := fun M => ModuleCat.of R (R ⊗[A] M)
    map := fun g => ModuleCat.ofHom (LinearMap.baseChange R g.hom)
    map_id := fun _ => by ext x; simp
    map_comp := fun _ _ => by ext x; simp
  }
  have hFAdd : F.Additive := {
    map_add := fun {X Y g₁ g₂} => by
      apply ModuleCat.hom_ext
      apply LinearMap.ext
      intro x
      exact LinearMap.congr_fun (LinearMap.baseChange_add (A := R) g₁.hom g₂.hom) x
  }
  have hFExact : ∀ (S : ShortComplex (ModuleCat.{v} A)), S.Exact → (S.map F).Exact := by
    intro S hS
    rw [ShortComplex.ShortExact.moduleCat_exact_iff_function_exact] at hS ⊢
    exact Module.Flat.lTensor_exact (R := A) (M := R) hS
  have hFLim : PreservesFiniteLimits F :=
    (Functor.preservesFiniteLimits_iff_forall_exact_map_and_mono F).mpr fun S hS => by
      refine ⟨hFExact S hS.exact, ?_⟩
      rw [ModuleCat.mono_iff_injective]
      exact Module.Flat.lTensor_preserves_injective_linearMap S.f.hom
        ((ModuleCat.mono_iff_injective S.f).mp hS.mono_f)
  have hFColim : PreservesFiniteColimits F :=
    (Functor.preservesFiniteColimits_iff_forall_exact_map_and_epi F).mpr fun S hS => by
      refine ⟨hFExact S hS.exact, ?_⟩
      rw [ModuleCat.epi_iff_surjective]
      exact LinearMap.lTensor_surjective R ((ModuleCat.epi_iff_surjective S.g).mp hS.epi_g)
  have hFHom : F.PreservesHomology := inferInstance
  have hFProj : F.PreservesProjectiveObjects := {
    projective_obj := fun {X} hX => by
      have : Module.Projective A X := (IsProjective.iff_projective (R := A) X).mpr hX
      have : Module.Projective R (R ⊗[A] X) := Module.Projective.tensorProduct
      exact (IsProjective.iff_projective (R := R) (F.obj X)).mp this
  }
  -- Compare tensoring before and after extension of scalars on each module.
  let L_A := (tensoringLeft (ModuleCat.{v} A)).obj (ModuleCat.of A M₀)
  let L_R := (tensoringLeft (ModuleCat.{max u v} R)).obj (ModuleCat.of R (R ⊗[A] M₀))
  let compEquiv : ∀ (Q : ModuleCat.{v} A),
      (L_A ⋙ F).obj Q ≃ₗ[R] (F ⋙ L_R).obj Q := fun Q =>
    ((AlgebraTensorModule.assoc A A R R M₀ Q).symm).trans
      ((AlgebraTensorModule.cancelBaseChange A R R (R ⊗[A] M₀) Q).symm)
  let compIso : ∀ (Q : ModuleCat.{v} A), (L_A ⋙ F).obj Q ≅ (F ⋙ L_R).obj Q := fun Q =>
    (compEquiv Q).toModuleIso
  have hnat : ∀ {Q₁ Q₂ : ModuleCat.{v} A} (g : Q₁ ⟶ Q₂),
      CategoryStruct.comp ((L_A ⋙ F).map g) (compIso Q₂).hom =
        CategoryStruct.comp (compIso Q₁).hom ((F ⋙ L_R).map g) := by
    intro Q₁ Q₂ g
    apply ModuleCat.hom_ext
    apply LinearMap.ext
    intro x
    induction x using TensorProduct.inductionOn with
    | add x₁ x₂ hx₁ hx₂ =>
      rw [map_add, map_add, hx₁, hx₂]
    | tmul r z =>
      induction z using TensorProduct.inductionOn with
      | add z₁ z₂ hz₁ hz₂ =>
        rw [TensorProduct.tmul_add, map_add, map_add, hz₁, hz₂]
      | tmul m q =>
        change compEquiv Q₂ (r ⊗ₜ[A] (m ⊗ₜ[A] g q)) =
          (LinearMap.lTensor (R ⊗[A] M₀) (LinearMap.baseChange R g.hom))
            (compEquiv Q₁ (r ⊗ₜ[A] (m ⊗ₜ[A] q)))
        rfl
  -- Apply the comparison to a projective resolution and commute homology with base change.
  let P : ProjectiveResolution (ModuleCat.of A N₀) := projectiveResolution (ModuleCat.of A N₀)
  let FP : ProjectiveResolution (F.obj (ModuleCat.of A N₀)) := F.mapProjectiveResolution P
  let iso1 : F.obj (((Tor (ModuleCat.{v} A) i).obj (ModuleCat.of A M₀)).obj (ModuleCat.of A N₀)) ≅
      F.obj ((HomologicalComplex.homologyFunctor (ModuleCat.{v} A) _ i).obj
        ((L_A.mapHomologicalComplex _).obj P.complex)) :=
    F.mapIso (P.isoLeftDerivedObj L_A i)
  let K := (L_A.mapHomologicalComplex _).obj P.complex
  let iso2 : F.obj ((HomologicalComplex.homologyFunctor (ModuleCat.{v} A) _ i).obj K) ≅
      (HomologicalComplex.homologyFunctor (ModuleCat.{max u v} R) _ i).obj
        ((F.mapHomologicalComplex _).obj K) :=
    ((K.sc i).mapHomologyIso F).symm
  let cpxIso : (F.mapHomologicalComplex _).obj K ≅
      (L_R.mapHomologicalComplex _).obj FP.complex :=
    HomologicalComplex.Hom.isoOfComponents
      (fun n => compIso (P.complex.X n))
      (fun i j _ => (hnat (P.complex.d i j)).symm)
  let iso3 : (HomologicalComplex.homologyFunctor (ModuleCat.{max u v} R) _ i).obj
        ((F.mapHomologicalComplex _).obj K) ≅
      (HomologicalComplex.homologyFunctor (ModuleCat.{max u v} R) _ i).obj
        ((L_R.mapHomologicalComplex _).obj FP.complex) :=
    (HomologicalComplex.homologyFunctor (ModuleCat.{max u v} R) _ i).mapIso cpxIso
  let iso4 : (HomologicalComplex.homologyFunctor (ModuleCat.{max u v} R) _ i).obj
        ((L_R.mapHomologicalComplex _).obj FP.complex) ≅
      ((Tor (ModuleCat.{max u v} R) i).obj (ModuleCat.of R (R ⊗[A] M₀))).obj
        (ModuleCat.of R (R ⊗[A] N₀)) :=
    (FP.isoLeftDerivedObj L_R i).symm
  exact ⟨(iso1 ≪≫ iso2 ≪≫ iso3 ≪≫ iso4).toLinearEquiv⟩

/-- A flat local extension carrying the maximal ideal onto the maximal ideal
preserves and reflects finite length of a tensor product. -/
theorem flat_baseChange_isFiniteLength_tensor_iff
    (A : Type*) [CommRing A] [IsLocalRing A]
    (R : Type*) [CommRing R] [IsLocalRing R] [Algebra A R]
    [IsLocalHom (algebraMap A R)] [Module.Flat A R]
    (hm : (maximalIdeal A).map (algebraMap A R) = maximalIdeal R)
    (M₀ N₀ : Type*) [AddCommGroup M₀] [Module A M₀] [AddCommGroup N₀] [Module A N₀]
    (M N : Type*) [AddCommGroup M] [Module R M] [AddCommGroup N] [Module R N]
    (eM : R ⊗[A] M₀ ≃ₗ[R] M) (eN : R ⊗[A] N₀ ≃ₗ[R] N) :
    IsFiniteLength R (M ⊗[R] N) ↔ IsFiniteLength A (M₀ ⊗[A] N₀) := by
  let e : R ⊗[A] (M₀ ⊗[A] N₀) ≃ₗ[R] M ⊗[R] N :=
    ((AlgebraTensorModule.assoc A A R R M₀ N₀).symm).trans
      (((AlgebraTensorModule.cancelBaseChange A R R (R ⊗[A] M₀) N₀).symm).trans
        (AlgebraTensorModule.congr eM eN))
  rw [← Module.length_ne_top_iff, ← Module.length_ne_top_iff, ← e.length_eq,
    IsLocalRing.length_baseChange A R, hm]
  have hlen1 : Module.length R (R ⧸ maximalIdeal R) = 1 := by
    have hsimple : IsSimpleModule R (R ⧸ maximalIdeal R) :=
      isSimpleModule_iff_quot_maximal.mpr ⟨maximalIdeal R, inferInstance, ⟨LinearEquiv.refl R _⟩⟩
    exact Module.length_eq_one_iff.mpr hsimple
  rw [hlen1, mul_one]

/-- The annihilator of a finite module extends along a flat algebra. -/
theorem annihilator_baseChange
    (A : Type*) [CommRing A] (R : Type*) [CommRing R] [Algebra A R] [Module.Flat A R]
    (M₀ : Type*) [AddCommGroup M₀] [Module A M₀] [Module.Finite A M₀] :
    Module.annihilator R (R ⊗[A] M₀) = (Module.annihilator A M₀).map (algebraMap A R) := by
  classical
  apply le_antisymm
  · obtain ⟨s, hs⟩ := ‹Module.Finite A M₀›
    let φ : A →ₗ[A] (s → M₀) := {
      toFun := fun a i => a • (i : M₀)
      map_add' := fun a b => by ext i; exact add_smul a b (i : M₀)
      map_smul' := fun a b => by ext i; exact mul_smul a b (i : M₀)
    }
    have hker : LinearMap.ker φ = Module.annihilator A M₀ := by
      ext a
      simp only [LinearMap.mem_ker, funext_iff, Pi.zero_apply, Module.mem_annihilator, φ,
        LinearMap.coe_mk, AddHom.coe_mk]
      constructor
      · intro h m
        have hm : m ∈ Submodule.span A (s : Set M₀) := by rw [hs]; trivial
        refine Submodule.span_induction ?_ ?_ ?_ ?_ hm
        · intro x hx; exact h ⟨x, hx⟩
        · exact smul_zero a
        · intro x y _ _ hx hy; rw [smul_add, hx, hy, add_zero]
        · intro c x _ hx; rw [smul_comm, hx, smul_zero]
      · intro h i; exact h (i : M₀)
    have hexact : Function.Exact (Module.annihilator A M₀).subtype φ := by
      rw [LinearMap.exact_iff, hker, Submodule.range_subtype]
    have hflat := Module.Flat.lTensor_exact (R := A) (M := R) hexact
    intro r hr
    rw [Module.mem_annihilator] at hr
    have hzero : (LinearMap.lTensor R φ) (r ⊗ₜ[A] (1 : A)) = 0 := by
      -- Test the tensor against the coordinates of a finite generating set.
      apply (TensorProduct.piRight A R R (fun _ : s => M₀)).injective
      rw [map_zero]
      ext i
      change r ⊗ₜ[A] (φ 1 i) = 0
      simpa [φ, TensorProduct.smul_tmul'] using hr (1 ⊗ₜ[A] (i : M₀))
    obtain ⟨z, hz⟩ := (hflat (r ⊗ₜ[A] (1 : A))).mp hzero
    have hrid := congrArg (Algebra.TensorProduct.rid A R R) hz
    have hlhs : Algebra.TensorProduct.rid A R R (r ⊗ₜ[A] (1 : A)) = r := by simp
    rw [hlhs] at hrid
    rw [← hrid]
    clear hz hzero hrid hr
    induction z using TensorProduct.inductionOn with
    | add z₁ z₂ hz₁ hz₂ =>
      rw [map_add, map_add]
      exact Ideal.add_mem _ hz₁ hz₂
    | tmul r' a =>
      have hval : Algebra.TensorProduct.rid A R R
          ((LinearMap.lTensor R (Module.annihilator A M₀).subtype) (r' ⊗ₜ[A] a)) =
          r' * algebraMap A R a.1 := by
        simp [Algebra.smul_def, mul_comm]
      rw [hval]
      exact Ideal.mul_mem_left _ r' (Ideal.mem_map_of_mem _ a.2)
  · rw [Ideal.map_le_iff_le_comap]
    intro a ha
    rw [Ideal.mem_comap, Module.mem_annihilator]
    intro x
    induction x using TensorProduct.inductionOn with
    | add x₁ x₂ hx₁ hx₂ => rw [smul_add, hx₁, hx₂, add_zero]
    | tmul r m =>
      change (algebraMap A R a * r) ⊗ₜ[A] m = 0
      rw [← Algebra.smul_def, TensorProduct.smul_tmul,
        Module.mem_annihilator.mp ha m, TensorProduct.tmul_zero]

/-- Support dimension of a finite module cannot decrease under flat local base change. -/
theorem supportDim_le_of_flat_local
    (A : Type*) [CommRing A] [IsLocalRing A]
    (R : Type*) [CommRing R] [IsLocalRing R] [Algebra A R]
    [IsLocalHom (algebraMap A R)] [Module.Flat A R]
    (M₀ : Type*) [AddCommGroup M₀] [Module A M₀] [Module.Finite A M₀]
    (M : Type*) [AddCommGroup M] [Module R M] [Module.Finite R M]
    (eM : R ⊗[A] M₀ ≃ₗ[R] M) :
    Module.supportDim A M₀ ≤ Module.supportDim R M := by
  by_cases hsub : Subsingleton M₀
  · rw [Module.supportDim_eq_bot_of_subsingleton]
    exact bot_le
  have hnt₀ : Nontrivial M₀ := not_subsingleton_iff_nontrivial.mp hsub
  have hff : Module.FaithfullyFlat A R := Module.FaithfullyFlat.of_flat_of_isLocalHom
  have hinj : Function.Injective (TensorProduct.mk A R M₀ 1) :=
    Module.FaithfullyFlat.tensorProduct_mk_injective M₀
  have hntM : Nontrivial M := by
    obtain ⟨x, y, hxy⟩ := exists_pair_ne M₀
    exact ⟨⟨eM (1 ⊗ₜ[A] x), eM (1 ⊗ₜ[A] y), fun h => hxy (hinj (eM.injective h))⟩⟩
  have _ : Nonempty (Module.support A M₀) := (Module.nonempty_support_of_nontrivial (R := A) (M := M₀)).to_subtype
  have _ : Nonempty (Module.support R M) := (Module.nonempty_support_of_nontrivial (R := R) (M := M)).to_subtype
  simp only [Module.supportDim, Order.krullDim_eq_iSup_length]
  apply WithBot.coe_le_coe.mpr
  apply iSup_le
  intro l
  -- Lift the chain by going down, then use the annihilator to check support at each prime.
  let l' : LTSeries (PrimeSpectrum A) := l.map Subtype.val (fun _ _ h => h)
  obtain ⟨Q, hQp, hQlo⟩ :=
    Ideal.exists_isPrime_liesOver_of_faithfullyFlat (B := R) l'.last.asIdeal
  obtain ⟨L, hLlen, _, hLmap⟩ := Ideal.exists_ltSeries_of_hasGoingDown l' Q
  have hLmem : ∀ k : Fin (L.length + 1), L k ∈ Module.support R M := by
    intro k
    rw [Module.mem_support_iff_of_finite]
    rw [← eM.annihilator_eq, annihilator_baseChange, Ideal.map_le_iff_le_comap]
    have hl'len : l'.length = l.length := rfl
    have hk_lt : k.1 < l'.length + 1 := by omega
    have hk_l : k.1 < l.length + 1 := by omega
    have hidx : k.1 < L.toList.length := by rw [RelSeries.length_toList]; exact k.2
    have hidx' : k.1 < l'.toList.length := by rw [RelSeries.length_toList]; exact hk_lt
    have hcomap : PrimeSpectrum.comap (algebraMap A R) (L k) = l' ⟨k.1, hk_lt⟩ := by
      have h1 : (List.map (PrimeSpectrum.comap (algebraMap A R)) L.toList)[k.1]'(by simpa using hidx) =
          l'.toList[k.1]'hidx' := by simp [hLmap]
      rw [List.getElem_map] at h1
      simpa [RelSeries.toList_getElem] using h1
    have hsupp := (l ⟨k.1, hk_l⟩).2
    rw [Module.mem_support_iff_of_finite] at hsupp
    have heq : (L k).asIdeal.comap (algebraMap A R) = (l ⟨k.1, hk_l⟩).1.asIdeal :=
      congrArg PrimeSpectrum.asIdeal hcomap
    rw [heq]
    exact hsupp
  let L' : LTSeries (Module.support R M) := {
    length := L.length
    toFun := fun k => ⟨L k, hLmem k⟩
    step := fun i => L.step i
  }
  have hlen : L'.length = l.length := hLlen
  calc (l.length : ℕ∞) = (L'.length : ℕ∞) := by rw [hlen]
    _ ≤ ⨆ p : LTSeries (Module.support R M), (p.length : ℕ∞) :=
        le_iSup (fun p : LTSeries (Module.support R M) => (p.length : ℕ∞)) L'

end Sublemma.Algebra
