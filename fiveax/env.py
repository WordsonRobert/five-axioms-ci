"""Provenance shared by run, determinism and budget."""
from __future__ import annotations
import platform, subprocess
from pathlib import Path
import numpy as np
import torch

ROOT = Path(__file__).resolve().parents[1]


def git(*a: str) -> str:
    return subprocess.run(["git", *a], cwd=ROOT, check=True, capture_output=True, text=True).stdout.strip()


def env_info() -> dict[str, object]:
    cuda = torch.cuda.is_available()
    return dict(python=platform.python_version(), platform=platform.platform(), cpu=platform.processor() or platform.machine(),
                torch=torch.__version__, numpy=np.__version__, threads=torch.get_num_threads(), cuda=torch.version.cuda if cuda else None,
                gpu=torch.cuda.get_device_name() if cuda else None)
