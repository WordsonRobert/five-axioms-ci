# Azure runbook: the private "gold" check (FC_PLAN §7, author decision 2026-12-24: no GitHub compute)

What it does: a clean rebuild of one commit on a machine that has never seen our build files. It then runs `lake comparator`, which
checks every registrable statement with both the Lean kernel and nanoda. Everything stays private: the code reaches the VM as a git bundle
you copy yourself, and the results come back as a tarball you upload to the Claude session.

## 1. Create the VM (Azure portal)
1. Virtual machines → Create.
   - Image: **Ubuntu Server 24.04 LTS**.
   - Size: the most memory your subscription allows, ideally **E4as_v5** (4 vCPU, 32 GiB) or **E8as_v5** (8 vCPU, 64 GiB). Azure for
     Students quotas are usually 4–6 vCPUs, and some sizes show "NotAvailableForSubscription"; try another region if so.
   - Disk: 64 GB.
2. Authentication: SSH key, user `azureuser`, not root.
3. Before creating: Management → **Auto-shutdown** on, and in Cost Management → Budgets, a budget alert (for example $20). The script also
   arms its own `shutdown -h +2880` (48 h).

## 2. Copy the repo and run
On your laptop. The agent will send you a fresh `five-axioms.bundle` and the commit sha to check.
```bash
scp five-axioms.bundle azureuser@<vm-ip>:~
ssh azureuser@<vm-ip>
git clone five-axioms.bundle tmp && cp tmp/scripts/vm/gold.sh . && rm -rf tmp
tmux new -s gold 'bash gold.sh ~/five-axioms.bundle <commit-sha>'      # detach with Ctrl-b d; reattach with tmux attach -t gold
```

## 3. Bring the results back
When it prints `done`:
```bash
scp azureuser@<vm-ip>:~/gold-<commit-sha>.tgz .
```
Upload that file into the Claude session. Then **stop or delete the VM** in the portal, because a stopped-but-allocated VM still bills.

## Expected time and cost (estimates, not measured on Azure)
- Kernel modules: about 17 CPU-h (L2-B, N = 30) plus about 10–15 CPU-h (A8, 5 seeds), run 2 at a time on 32 GB, so roughly 15–20 h wall.
- Comparator's replay is single-process and its time is unmeasured for these proofs. Budget another 10–30 h.
- On E4as_v5 at about $0.23/h, that is roughly $6–12. The 48 h auto-stop caps it.

## What the script checks, in order
1. Fresh clone at the exact commit, with no build artifacts.
2. Lean, lake and leanchecker are byte-identical to the official v4.37.1 release (`ci/TOOLCHAIN.sha256`; the agent verified this against
   the release tarball). nanoda's hash is compared with the copy in this container.
3. Only Mathlib's cache is downloaded; this is a stated trust assumption. All project files are rebuilt.
4. Protected files match your manifest (`ci/FROZEN.manifest.copy`).
5. Kernel modules are built with memory-aware parallelism and every exit code is checked. Then `lake comparator` runs.
6. `gold.json` records the verdict, CPU-hours, peak memory, and the label: "gold-checked (two-kernel)" or "gold FAILED".

Deviation from Comparator's strictest setup, recorded: the solution is pre-built in the same fresh VM before Comparator runs. Comparator
would otherwise build it inside its sandbox with uncontrolled parallelism, which can run out of memory. This matters only against an
adversarial solution author, and the solution here is our own code.
