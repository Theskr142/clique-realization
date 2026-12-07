set -eu
src=$(CDPATH= cd -- "$(dirname -- "$0")" && pwd)
tmp=$(mktemp -d)
trap 'rm -rf -- "$tmp"' EXIT
cp "$src"/AnchoredCloning.lean "$src"/AnchoredCount.lean "$src"/AnchoredStep.lean "$src"/AnchoredParts.lean "$src"/AnchoredNormalize.lean "$src"/AnchoredDelete.lean "$src"/AnchoredTemplate.lean "$src"/SizeCertificate.lean "$src"/BlowupCount.lean "$src"/FeasibleTemplate.lean "$src"/UnorderedProfile.lean "$tmp"
cd "$tmp"
LEAN=${LEAN:-lean}
"$LEAN" -o AnchoredCloning.olean AnchoredCloning.lean
"$LEAN" -o AnchoredCount.olean AnchoredCount.lean
export LEAN_PATH="$PWD${LEAN_PATH:+:$LEAN_PATH}"
"$LEAN" -o AnchoredStep.olean AnchoredStep.lean
"$LEAN" -o AnchoredParts.olean AnchoredParts.lean
"$LEAN" -o AnchoredNormalize.olean AnchoredNormalize.lean
"$LEAN" -o AnchoredDelete.olean AnchoredDelete.lean
"$LEAN" -o AnchoredTemplate.olean AnchoredTemplate.lean
"$LEAN" -o BlowupCount.olean BlowupCount.lean
"$LEAN" -o FeasibleTemplate.olean FeasibleTemplate.lean
"$LEAN" UnorderedProfile.lean
"$LEAN" SizeCertificate.lean
