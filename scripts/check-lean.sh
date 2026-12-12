#!/usr/bin/env bash
# Compile all standalone MSFS modules into a fresh import path and check
# every local declaration, including generated auxiliaries, for hidden axioms.
set -euo pipefail
cd "$(dirname "$0")/../proofs"
work=$(mktemp -d)
trap 'rm -rf "$work"' EXIT
export LEAN_PATH="$work"
modules=(
  RestrictedMinima BoundedStageSites RebuiltPowersetDescent RawDescentRelation
  PointProbeValues EffectiveDescent IntrinsicClassifierDescent DescentReachability
  StrCatActions Lawvere MarkedSiteLifting SiteColimits SiteCoverage
  MinimalFibreObstruction FiniteSupportObstruction CommonFactorNerve
  LiftObstructions ProbeCoverage UniversalCounit ExternalGauges InternalGauges
  PrincipalRebuild GeneratorLift ChainObstruction SplitTest
)
for mod in "${modules[@]}"; do
  lean -DwarningAsError=true -o "$work/$mod.olean" "$mod.lean"
  printf 'import %s\n' "$mod" >> "$work/Audit.lean"
done
for file in *.lean; do
  if [[ ! -s "$work/${file%.lean}.olean" ]]; then
    echo "Missing proof module in check-lean.sh: $file" >&2
    exit 1
  fi
done
printf 'import Lean\nopen Lean\n#eval show CoreM Unit from do\n  let localModules := #[' >> "$work/Audit.lean"
printf '"%s",' "${modules[@]}" >> "$work/Audit.lean"
cat >> "$work/Audit.lean" <<'LEAN'
  ]
  -- Only these results use classical representative selection or
  -- excluded middle. No blanket exception applies to their modules.
  let classical := [
    "MSFS.RestrictedMinima.Powerset.OrderIso.inhabited",
    "MSFS.RestrictedMinima.Powerset.OrderIso.map_atomic",
    "MSFS.RestrictedMinima.Powerset.OrderIso.atom_index_injection",
    "MSFS.RestrictedMinima.ClassComparison.fibre_bijection",
    "MSFS.PointProbeValues.pointSheafification",
    "MSFS.PointProbeValues.pointSheafification._proof_2",
    "MSFS.PointProbeValues.raw_relation_iff_point_bijection",
    "MSFS.PointProbeValues.completed_representables_iso_iff",
    "MSFS.PointProbeValues.visible_indices",
    "MSFS.PointProbeValues.cofinal_image_no_small_code",
    "MSFS.PointProbeValues.no_comparison_of_cofinal_values"]
  let env ← getEnv
  let mods := env.header.moduleNames
  let mut seen : Std.HashSet String := {}
  let mut checked := 0
  for (n, _) in env.constants.map₁.toList do
    if let some idx := env.getModuleIdxFor? n then
      let owner := mods[idx]!.toString
      if localModules.contains owner then
        seen := seen.insert owner
        checked := checked + 1
        let deps ← collectAxioms n
        for ax in deps do
          if ax == ``propext || ax == ``Quot.sound then continue
          if ax == ``Classical.choice && classical.contains n.toString then continue
          throwError "Unexpected axiom {ax} in {owner}.{n}"
  for m in localModules do
    unless seen.contains m do throwError "No declarations audited for {m}"
  for key in [``MSFS.SplitTest.iff_splits, ``MSFS.SplitTest.missing,
              ``MSFS.GeneratorLift.idem4_iff_certificate,
              ``MSFS.ChainObstruction.no_equivalence,
              ``MSFS.InternalGauges.idem4_iff_lift, ``MSFS.ProbeCoverage.exact_iff,
              ``MSFS.RestrictedMinima.ClassComparison.small_minimum_obstruction,
              ``MSFS.CommonFactorNerve.factor_iff_diamond,
              ``MSFS.RestrictedMinima.finite_subsets_forced] do
    unless (← collectAxioms key).isEmpty do throwError "Expected no axioms for {key}"
  IO.println s!"MSFS: {seen.size} modules, {checked} declarations checked."
LEAN
lean -DwarningAsError=true --stdin < "$work/Audit.lean"
